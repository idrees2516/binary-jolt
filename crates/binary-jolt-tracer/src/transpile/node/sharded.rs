use std::{
    collections::HashMap,
    mem::MaybeUninit,
    sync::{
        atomic::{AtomicBool, Ordering},
        mpsc, Arc, LazyLock, Mutex, OnceLock, RwLock,
    },
};

use binary_jolt_arith::{
    family::{
        binary::{CarrylessRecord, GfRecord},
        capacity::RecordType,
    },
    integer::{bigint::BigintOutputs, MOpcode},
    records::{BigintCallRecord, ExecutionRecords, KeccakRecord},
    straddle::{source_kind, Pair},
    Addon, Bytecode, Configuration, KeccakCallExt, MemoryCall,
};
#[cfg(not(all(target_arch = "x86_64", target_feature = "pclmulqdq")))]
use binary_jolt_isa::carryless_product;
use binary_jolt_isa::{
    BinaryMultiply, DecodeMode, GfPairWords, KeccakCall, PortCall, PortCycle, PortWords,
    SecondWord, SourceExecutionError, SourceTraceError, SourceTraceRow, INSTRUCTION_BYTES,
};
use blake3::{Hash, Hasher};
use common::{
    constants::RAM_START_ADDRESS,
    jolt_device::{JoltDevice, MemoryConfig},
    protected_words::ProtectedWords,
};
use jolt_program::{
    execution::{ExecutionDimensions, TraceError, TraceInputs, TraceOutput},
    preprocess::ram::code_region,
};
use jolt_riscv::{
    RamAccess, RamRead, RegisterRead, RegisterState, RegisterWrite, SourceInstructionKind as Kind,
};
use rayon::{prelude::*, ThreadPool, ThreadPoolBuilder};

use super::{
    super::{
        base_packets::{check_row_bound, release::BaseKey, NativeBasePlan},
        checked_device, gf128, TranspileError,
    },
    RamBounds,
};
#[cfg(test)]
use crate::source_trace::MALFORM_PORT;
use crate::{
    source_trace::{
        latch_halt, port_scratch,
        ram::{advise_hugepage, AccessWidth, RamWords},
        DecodedInstruction, KeccakTrace, MemoryAccess, PortCapture, SourceCpu, SourceProgram,
        SourceTracerBackend,
    },
    BinaryJoltProgram,
};

const HAS_RS1: u8 = 1;
const HAS_RS2: u8 = 2;
const HAS_RD: u8 = 4;
const SELF_JUMP_CONTINUES: u8 = 8;
const NO_M_OPCODE: u8 = u8::MAX;
const MAX_DIRECT_SLOTS: usize = 1 << 24;
// 131,072 * 80 B = 10 MiB = exact 5 * 2 MiB transparent huge pages per batch.
const FAST_BATCH_ROWS: usize = 1 << 17;
// Matches the recursion node row cap (67,108,864 rows = 5.37 GiB virtual, demand-paged).
const DIRECT_ROW_RESERVE_CAP: usize = 1 << 26;

#[derive(Clone, Copy)]
#[repr(u8)]
enum NodeOp {
    Empty = 0,
    Lui,
    Auipc,
    Jal,
    Jalr,
    Beq,
    Bne,
    Blt,
    Bge,
    Bltu,
    Bgeu,
    Addi,
    Slti,
    Sltiu,
    Xori,
    Ori,
    Andi,
    Slli,
    Srli,
    Srai,
    Add,
    Sub,
    Sll,
    Slt,
    Sltu,
    Xor,
    Srl,
    Sra,
    Or,
    And,
    Fence,
    Addiw,
    Slliw,
    Srliw,
    Sraiw,
    Addw,
    Subw,
    Sllw,
    Srlw,
    Sraw,
    Mul,
    Mulh,
    Mulhsu,
    Mulhu,
    Div,
    Divu,
    Rem,
    Remu,
    Mulw,
    Divw,
    Divuw,
    Remw,
    Remuw,
    Lb,
    Lbu,
    Lh,
    Lhu,
    Lw,
    Lwu,
    Ld,
    Sb,
    Sh,
    Sw,
    Sd,
    Clmul,
    Clmulh,
    Clmulr,
    Fmul128,
    Fmacc128,
    Fhorner128,
    KeccakF,
    KeccakFXor,
    Sha3_256_64,
    Keccak256_64,
    ColdPort,
    HaltSuccess,
    HaltEbreak,
    InvalidExtension,
    InvalidPort,
    Unsupported,
}

#[derive(Clone, Copy)]
#[repr(C)]
struct NodeInst {
    op: NodeOp,
    rs1: u8,
    rs2: u8,
    rd: u8,
    flags: u8,
    m_index: u8,
    _pad: u16,
    imm: i32,
    index: u32,
}

const _: () = assert!(size_of::<NodeInst>() == 16);

impl NodeInst {
    const EMPTY: Self = Self {
        op: NodeOp::Empty,
        rs1: 0,
        rs2: 0,
        rd: 0,
        flags: 0,
        m_index: NO_M_OPCODE,
        _pad: 0,
        imm: 0,
        index: u32::MAX,
    };
}

struct FastNodeTable {
    base: u64,
    slots: Vec<NodeInst>,
}

impl FastNodeTable {
    fn build(decoded: &[DecodedInstruction], bytecode: &Bytecode) -> Result<Self, TranspileError> {
        let mut base = u64::MAX;
        let mut highest = None::<u64>;
        for inst in decoded {
            let addr = inst.instruction.address();
            base = base.min(addr);
            highest = Some(highest.map_or(addr, |h| h.max(addr)));
        }
        let Some(highest) = highest else {
            return Ok(Self {
                base: 0,
                slots: Vec::new(),
            });
        };
        if !base.is_multiple_of(4) {
            return Err(TranspileError::TraceLog(
                "unaligned instruction address in native node table",
            ));
        }
        let span = highest.checked_sub(base).ok_or(TranspileError::TraceLog(
            "native node bytecode address range overflow",
        ))?;
        if !span.is_multiple_of(4) {
            return Err(TranspileError::TraceLog(
                "unaligned instruction address in native node table",
            ));
        }
        let num_slots = (span >> 2)
            .checked_add(1)
            .and_then(|count| usize::try_from(count).ok())
            .filter(|&count| count <= MAX_DIRECT_SLOTS)
            .ok_or(TranspileError::TraceLog(
                "native node bytecode exceeds direct instruction table capacity",
            ))?;
        let mut slots = vec![NodeInst::EMPTY; num_slots];
        for (raw_index, inst) in decoded.iter().enumerate() {
            let pc = inst.instruction.address();
            let offset = pc.checked_sub(base).ok_or(TranspileError::TraceLog(
                "native node instruction address below table base",
            ))?;
            if !offset.is_multiple_of(4) {
                return Err(TranspileError::TraceLog(
                    "unaligned instruction address in native node table",
                ));
            }
            let slot = usize::try_from(offset >> 2).map_err(|_| {
                TranspileError::TraceLog("native node instruction slot index overflow")
            })?;
            let index = u32::try_from(raw_index)
                .map_err(|_| TranspileError::TraceLog("native node instruction count overflow"))?;
            let o = inst.operands;
            let imm_u64 = o.imm as u64;
            let imm = imm_u64 as i32;
            if i64::from(imm) as u64 != imm_u64 {
                return Err(TranspileError::TraceLog(
                    "native node instruction immediate out of i32 range",
                ));
            }
            let rs1 = o.rs1.unwrap_or(0);
            let rs2 = o.rs2.unwrap_or(0);
            let rd = o.rd.unwrap_or(0);
            if rs1 >= 32 || rs2 >= 32 || rd >= 32 {
                return Err(TranspileError::TraceLog(
                    "native node instruction register out of range",
                ));
            }
            let lowered_index = bytecode.index_of_pc(pc);
            let m_op = lowered_index
                .and_then(|i| bytecode.rows().get(i))
                .and_then(|row| row.mode)
                .and_then(MOpcode::from_mode);
            let has_lowered_index = lowered_index.and_then(|i| u32::try_from(i).ok()).is_some();
            let inline = inst.instruction.source_instruction().row().inline;
            let op = if let Some(access) = inst.access() {
                match access {
                    MemoryAccess::Load { .. } => match inst.kind {
                        Kind::LB => NodeOp::Lb,
                        Kind::LBU => NodeOp::Lbu,
                        Kind::LH => NodeOp::Lh,
                        Kind::LHU => NodeOp::Lhu,
                        Kind::LW => NodeOp::Lw,
                        Kind::LWU => NodeOp::Lwu,
                        Kind::LD => NodeOp::Ld,
                        _ => {
                            return Err(SourceTraceError::UnsupportedInstruction {
                                pc,
                                kind: inst.kind,
                            }
                            .into())
                        }
                    },
                    MemoryAccess::Store { .. } => match inst.kind {
                        Kind::SB => NodeOp::Sb,
                        Kind::SH => NodeOp::Sh,
                        Kind::SW => NodeOp::Sw,
                        Kind::SD => NodeOp::Sd,
                        _ => {
                            return Err(SourceTraceError::UnsupportedInstruction {
                                pc,
                                kind: inst.kind,
                            }
                            .into())
                        }
                    },
                }
            } else if let Some(call) = inst.port_call() {
                if !has_lowered_index {
                    NodeOp::InvalidPort
                } else {
                    match call {
                        MemoryCall::Keccak(KeccakCall::KeccakF) => NodeOp::KeccakF,
                        MemoryCall::Keccak(KeccakCall::KeccakFXor) => NodeOp::KeccakFXor,
                        MemoryCall::Keccak(KeccakCall::Sha3_256_64) => NodeOp::Sha3_256_64,
                        MemoryCall::Keccak(KeccakCall::Keccak256_64) => NodeOp::Keccak256_64,
                        MemoryCall::Bigint(_) => NodeOp::ColdPort,
                    }
                }
            } else if inline.and_then(MemoryCall::from_key).is_some() {
                NodeOp::Unsupported
            } else if let Some(binary) = inline.and_then(BinaryMultiply::from_key) {
                let valid_regs = o.rd.is_some()
                    && o.rs1.is_some()
                    && o.rs2.is_some()
                    && match binary {
                        BinaryMultiply::Clmul | BinaryMultiply::Clmulh | BinaryMultiply::Clmulr => {
                            true
                        }
                        BinaryMultiply::Fmul128
                        | BinaryMultiply::Fmacc128
                        | BinaryMultiply::Fhorner128 => [rd, rs1, rs2]
                            .into_iter()
                            .all(|r| (2..=30).contains(&r) && r.is_multiple_of(2)),
                    };
                if !valid_regs {
                    NodeOp::Unsupported
                } else if !has_lowered_index {
                    NodeOp::InvalidExtension
                } else {
                    match binary {
                        BinaryMultiply::Clmul => NodeOp::Clmul,
                        BinaryMultiply::Clmulh => NodeOp::Clmulh,
                        BinaryMultiply::Clmulr => NodeOp::Clmulr,
                        BinaryMultiply::Fmul128 => NodeOp::Fmul128,
                        BinaryMultiply::Fmacc128 => NodeOp::Fmacc128,
                        BinaryMultiply::Fhorner128 => NodeOp::Fhorner128,
                    }
                }
            } else {
                match inst.kind {
                    Kind::LUI => NodeOp::Lui,
                    Kind::AUIPC => NodeOp::Auipc,
                    Kind::JAL => NodeOp::Jal,
                    Kind::JALR => NodeOp::Jalr,
                    Kind::BEQ => NodeOp::Beq,
                    Kind::BNE => NodeOp::Bne,
                    Kind::BLT => NodeOp::Blt,
                    Kind::BGE => NodeOp::Bge,
                    Kind::BLTU => NodeOp::Bltu,
                    Kind::BGEU => NodeOp::Bgeu,
                    Kind::ADDI => NodeOp::Addi,
                    Kind::SLTI => NodeOp::Slti,
                    Kind::SLTIU => NodeOp::Sltiu,
                    Kind::XORI => NodeOp::Xori,
                    Kind::ORI => NodeOp::Ori,
                    Kind::ANDI => NodeOp::Andi,
                    Kind::SLLI => NodeOp::Slli,
                    Kind::SRLI => NodeOp::Srli,
                    Kind::SRAI => NodeOp::Srai,
                    Kind::ADD => NodeOp::Add,
                    Kind::SUB => NodeOp::Sub,
                    Kind::SLL => NodeOp::Sll,
                    Kind::SLT => NodeOp::Slt,
                    Kind::SLTU => NodeOp::Sltu,
                    Kind::XOR => NodeOp::Xor,
                    Kind::SRL => NodeOp::Srl,
                    Kind::SRA => NodeOp::Sra,
                    Kind::OR => NodeOp::Or,
                    Kind::AND => NodeOp::And,
                    Kind::FENCE => NodeOp::Fence,
                    Kind::ADDIW => NodeOp::Addiw,
                    Kind::SLLIW => NodeOp::Slliw,
                    Kind::SRLIW => NodeOp::Srliw,
                    Kind::SRAIW => NodeOp::Sraiw,
                    Kind::ADDW => NodeOp::Addw,
                    Kind::SUBW => NodeOp::Subw,
                    Kind::SLLW => NodeOp::Sllw,
                    Kind::SRLW => NodeOp::Srlw,
                    Kind::SRAW => NodeOp::Sraw,
                    Kind::MUL => NodeOp::Mul,
                    Kind::MULH => NodeOp::Mulh,
                    Kind::MULHSU => NodeOp::Mulhsu,
                    Kind::MULHU => NodeOp::Mulhu,
                    Kind::DIV => NodeOp::Div,
                    Kind::DIVU => NodeOp::Divu,
                    Kind::REM => NodeOp::Rem,
                    Kind::REMU => NodeOp::Remu,
                    Kind::MULW => NodeOp::Mulw,
                    Kind::DIVW => NodeOp::Divw,
                    Kind::DIVUW => NodeOp::Divuw,
                    Kind::REMW => NodeOp::Remw,
                    Kind::REMUW => NodeOp::Remuw,
                    Kind::JoltSuccess => NodeOp::HaltSuccess,
                    Kind::EBREAK => NodeOp::HaltEbreak,
                    _ => NodeOp::Unsupported,
                }
            };
            let self_jump_continues = inst
                .instruction
                .try_jolt_instruction_row()
                .is_ok_and(|row| !row.self_jump_repeats());
            let is_m_op = matches!(
                op,
                NodeOp::Mul
                    | NodeOp::Mulh
                    | NodeOp::Mulhsu
                    | NodeOp::Mulhu
                    | NodeOp::Div
                    | NodeOp::Divu
                    | NodeOp::Rem
                    | NodeOp::Remu
                    | NodeOp::Mulw
                    | NodeOp::Divw
                    | NodeOp::Divuw
                    | NodeOp::Remw
                    | NodeOp::Remuw
            );
            if m_op.is_some() && !is_m_op {
                return Err(TranspileError::TraceLog(
                    "bytecode M opcode mode on non-M instruction",
                ));
            }
            let flags = u8::from(o.rs1.is_some())
                | (u8::from(o.rs2.is_some()) << 1)
                | (u8::from(o.rd.is_some()) << 2)
                | (u8::from(self_jump_continues) << 3);
            // Redirect writes to x0 into dead sink slot 32 so regs[0] stays 0 without rewriting it;
            // `rd & 31` always recovers the architectural register number.
            let rd_slot = if rd == 0 { 32 } else { rd };
            slots[slot] = NodeInst {
                op,
                rs1,
                rs2,
                rd: rd_slot,
                flags,
                m_index: m_op.map_or(NO_M_OPCODE, |m| m as u8),
                _pad: 0,
                imm,
                index,
            };
        }
        Ok(Self { base, slots })
    }

    #[inline(always)]
    fn slot_for_pc(&self, pc: u64) -> Option<usize> {
        let delta = pc.checked_sub(self.base)?;
        if !delta.is_multiple_of(4) {
            return None;
        }
        let slot = (delta >> 2) as usize;
        (slot < self.slots.len()).then_some(slot)
    }
}

struct LoadedNodeImage {
    memory_config: MemoryConfig,
    entry: u64,
    words: Vec<u64>,
    capacity: usize,
}

impl LoadedNodeImage {
    fn load(
        program: &BinaryJoltProgram,
        memory_config: MemoryConfig,
        memory_init: &[(u64, u8)],
    ) -> Result<Self, SourceTraceError> {
        let (entry, words) = RamWords::load(program, &memory_config, memory_init)?;
        let (ram, touched) = words.flat_parts();
        Ok(Self {
            memory_config,
            words: ram[..touched].to_vec(),
            capacity: ram.len(),
            entry,
        })
    }

    fn alloc_ram(&self) -> RamWords {
        let mut words = vec![0_u64; self.capacity];
        advise_hugepage(&mut words);
        words[..self.words.len()].copy_from_slice(&self.words);
        RamWords::from_flat(words, self.words.len())
    }
}

struct PooledRam {
    ram: RamWords,
    dirty_end: usize,
}

struct FastRamPool {
    image: OnceLock<LoadedNodeImage>,
    loading: Mutex<()>,
    pool: Mutex<Vec<PooledRam>>,
}

impl Default for FastRamPool {
    fn default() -> Self {
        Self {
            image: OnceLock::new(),
            loading: Mutex::new(()),
            pool: Mutex::new(Vec::new()),
        }
    }
}

struct RamLease<'a> {
    pool: Option<&'a Mutex<Vec<PooledRam>>>,
    cpu: Option<SourceCpu>,
    dirty_end: usize,
    capacity: usize,
}

impl RamLease<'_> {
    #[inline]
    fn cpu(&mut self) -> &mut SourceCpu {
        self.cpu
            .as_mut()
            .unwrap_or_else(|| unreachable!("RamLease holds SourceCpu until finish or drop"))
    }

    #[inline]
    fn note_written_end(&mut self, end_word: usize) {
        if end_word > self.dirty_end {
            self.dirty_end = end_word;
        }
    }

    fn finish_ok(mut self, trace_length: usize) -> (Vec<u8>, JoltDevice) {
        let mut cpu = self
            .cpu
            .take()
            .unwrap_or_else(|| unreachable!("RamLease holds SourceCpu until finish"));
        cpu.trace_len = trace_length;
        let (advice, ram, _, device) = cpu.finish();
        self.return_ram(ram);
        (advice.into_bytes(), device)
    }

    fn return_ram(&self, ram: RamWords) {
        let Some(pool) = self.pool else {
            return;
        };
        if ram.flat_parts().0.len() != self.capacity {
            return;
        }
        if let Ok(mut guard) = pool.lock() {
            // Keep one hot hugepage RAM buffer for large configs so RSS stays bounded.
            let max_cached = if self.capacity * size_of::<u64>() <= (64 << 20) {
                2
            } else {
                1
            };
            if guard.len() < max_cached {
                guard.push(PooledRam {
                    ram,
                    dirty_end: self.dirty_end.min(self.capacity),
                });
            }
        }
    }
}

impl FastRamPool {
    fn primary(
        &self,
        program: &BinaryJoltProgram,
        memory_config: MemoryConfig,
        memory_init: &[(u64, u8)],
    ) -> Result<&LoadedNodeImage, TranspileError> {
        if let Some(image) = self.image.get() {
            return Ok(image);
        }
        let _guard = self.loading.lock().map_err(|_| TranspileError::Producer)?;
        if let Some(image) = self.image.get() {
            return Ok(image);
        }
        let image = LoadedNodeImage::load(program, memory_config, memory_init)?;
        Ok(self.image.get_or_init(|| image))
    }

    fn checkout<'a>(
        &'a self,
        program: &BinaryJoltProgram,
        inputs: TraceInputs,
        device: JoltDevice,
        memory_init: &[(u64, u8)],
    ) -> Result<RamLease<'a>, TranspileError> {
        let primary = self.primary(program, inputs.memory_config, memory_init)?;
        if primary.memory_config == inputs.memory_config {
            let mut reused = self.pool.lock().ok().and_then(|mut guard| guard.pop());
            let ram = match reused.take() {
                Some(mut pooled) if pooled.ram.flat_parts().0.len() == primary.capacity => {
                    let init_len = primary.words.len();
                    let clear_end = pooled.dirty_end.min(primary.capacity);
                    let (ptr, len) = pooled.ram.native_flat_parts_tracked();
                    // SAFETY: `pooled.ram` is uniquely owned here and has `len == primary.capacity`.
                    let words = unsafe { std::slice::from_raw_parts_mut(ptr, len) };
                    words[..init_len].copy_from_slice(&primary.words);
                    if clear_end > init_len {
                        words[init_len..clear_end].fill(0);
                    }
                    pooled.ram
                }
                _ => primary.alloc_ram(),
            };
            let cpu = SourceCpu::from_device(primary.entry, ram, device, inputs.advice_tape);
            Ok(RamLease {
                pool: Some(&self.pool),
                cpu: Some(cpu),
                dirty_end: primary.words.len(),
                capacity: primary.capacity,
            })
        } else {
            let image = LoadedNodeImage::load(program, inputs.memory_config, memory_init)?;
            let ram = image.alloc_ram();
            let cpu = SourceCpu::from_device(image.entry, ram, device, inputs.advice_tape);
            Ok(RamLease {
                pool: None,
                cpu: Some(cpu),
                dirty_end: image.words.len(),
                capacity: image.capacity,
            })
        }
    }
}

struct FastNodeProgram {
    source: Arc<SourceProgram>,
    table: FastNodeTable,
    memory_init: Vec<(u64, u8)>,
    ram_pool: FastRamPool,
    protected: Option<ProtectedWords>,
    lowest_address: u64,
    allow_misaligned: bool,
    first_pc: u64,
}

#[derive(Clone, Copy)]
struct FastRoSlice {
    ptr: *const u8,
    start: u64,
    len_aligned: u64,
}

impl FastRoSlice {
    fn new(start: u64, end: u64, data: &[u8]) -> Self {
        let clamped_end = end.min(RAM_START_ADDRESS);
        let len_aligned = if start.is_multiple_of(8) {
            (data.len() as u64).min(clamped_end.saturating_sub(start)) & !7
        } else {
            0
        };
        Self {
            ptr: data.as_ptr(),
            start,
            len_aligned,
        }
    }

    #[inline]
    fn read_word(self, aligned: u64) -> Option<u64> {
        let off = aligned.wrapping_sub(self.start);
        if off < self.len_aligned {
            // SAFETY: `aligned` is 8-byte aligned and `off + 8 <= self.len_aligned <= backing.len()`.
            Some(u64::from_le_bytes(unsafe {
                self.ptr
                    .add(off as usize)
                    .cast::<[u8; 8]>()
                    .read_unaligned()
            }))
        } else {
            None
        }
    }

    #[inline]
    fn read_words(self, addr: u64, dst: &mut [u64]) -> bool {
        let Some(off) = addr.checked_sub(self.start) else {
            return false;
        };
        let span = (dst.len() as u64) * 8;
        if off < self.len_aligned && span <= self.len_aligned - off {
            let base = off as usize;
            for (i, slot) in dst.iter_mut().enumerate() {
                // SAFETY: `base + (i + 1) * 8 <= self.len_aligned <= backing.len()`.
                *slot = u64::from_le_bytes(unsafe {
                    self.ptr
                        .add(base + i * 8)
                        .cast::<[u8; 8]>()
                        .read_unaligned()
                });
            }
            true
        } else {
            false
        }
    }
}

#[derive(Clone, Copy)]
struct FastRoRegions {
    adv: FastRoSlice,
    inp: FastRoSlice,
    tadv: FastRoSlice,
}

impl FastRoRegions {
    fn from_device(device: &JoltDevice) -> Self {
        let layout = &device.memory_layout;
        Self {
            adv: FastRoSlice::new(
                layout.untrusted_advice_start,
                layout.untrusted_advice_end,
                &device.untrusted_advice,
            ),
            inp: FastRoSlice::new(layout.input_start, layout.input_end, &device.inputs),
            tadv: FastRoSlice::new(
                layout.trusted_advice_start,
                layout.trusted_advice_end,
                &device.trusted_advice,
            ),
        }
    }

    #[inline(never)]
    fn load_word(&self, aligned: u64) -> Option<u64> {
        self.adv
            .read_word(aligned)
            .or_else(|| self.inp.read_word(aligned))
            .or_else(|| self.tadv.read_word(aligned))
    }

    #[inline]
    fn read_words(&self, addr: u64, dst: &mut [u64]) -> bool {
        self.adv.read_words(addr, dst)
            || self.inp.read_words(addr, dst)
            || self.tadv.read_words(addr, dst)
    }
}

#[derive(Clone, Copy)]
struct FastSecondWord {
    row: usize,
    old: u64,
}

struct FastKeccakCall {
    cycle: usize,
    flavour: KeccakCall,
    addrs: [u64; 3],
    s12: [u64; 25],
    // For KeccakF/KeccakFXor: port 0 (25 words).
    // For Sha3_256_64/Keccak256_64: [0..4]=port0, [4..8]=port1, [8..12]=port2.
    pre0: [u64; 25],
    // Used only for KeccakFXor port 1 (17 words).
    pre1: [u64; 17],
    // Written port pre_value ^ post_value (25 words for sponge, 4 for short).
    deltas: [u64; 25],
}

impl FastKeccakCall {
    fn port_cycle(&self) -> PortCycle {
        let ports = match self.flavour {
            KeccakCall::KeccakF => vec![PortWords {
                first_address: self.addrs[0],
                pre_words: self.pre0.to_vec(),
                xor_deltas: Some(self.deltas.to_vec()),
            }],
            KeccakCall::KeccakFXor => vec![
                PortWords {
                    first_address: self.addrs[0],
                    pre_words: self.pre0.to_vec(),
                    xor_deltas: Some(self.deltas.to_vec()),
                },
                PortWords {
                    first_address: self.addrs[1],
                    pre_words: self.pre1.to_vec(),
                    xor_deltas: None,
                },
            ],
            KeccakCall::Sha3_256_64 | KeccakCall::Keccak256_64 => vec![
                PortWords {
                    first_address: self.addrs[0],
                    pre_words: self.pre0[0..4].to_vec(),
                    xor_deltas: None,
                },
                PortWords {
                    first_address: self.addrs[1],
                    pre_words: self.pre0[4..8].to_vec(),
                    xor_deltas: None,
                },
                PortWords {
                    first_address: self.addrs[2],
                    pre_words: self.pre0[8..12].to_vec(),
                    xor_deltas: Some(self.deltas[0..4].to_vec()),
                },
            ],
        };
        PortCycle {
            cycle: self.cycle,
            call: PortCall::Keccak(self.flavour),
            ports,
        }
    }

    fn record(&self) -> KeccakRecord {
        let mut s12 = [0_u64; 32];
        s12[..25].copy_from_slice(&self.s12);
        KeccakRecord {
            s12,
            flags: std::array::from_fn(|index| index == self.flavour.index()),
            cycle: self.cycle,
            first_addresses: self.addrs,
            increment: self.deltas,
        }
    }
}

struct RecycledSlab {
    old_words: Vec<u64>,
    second_words: Vec<FastSecondWord>,
    keccaks: Vec<FastKeccakCall>,
    cold_ports: Vec<PortCycle>,
}

struct BatchBoundary {
    row: usize,
    pc: u64,
    slot: usize,
    regs: [u64; 32],
}

struct FastBatch {
    start: BatchBoundary,
    end: BatchBoundary,
    old_words: Vec<u64>,
    second_words: Vec<FastSecondWord>,
    keccaks: Vec<FastKeccakCall>,
    cold_ports: Vec<PortCycle>,
}

struct ExpandedBatch {
    written_rows: usize,
    second_words: Vec<SecondWord>,
    ports: Vec<PortCycle>,
    gf_pairs: Vec<GfPairWords>,
    records: ExecutionRecords,
    m_counts: [u64; MOpcode::ALL.len()],
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct ShardedKey {
    base: BaseKey,
    protected: Hash,
}

#[expect(
    unused_results,
    reason = "Hasher::update returns the hasher for chaining"
)]
fn protected_digest(protected_words: Option<&ProtectedWords>) -> Hash {
    let mut hasher = Hasher::new();
    hasher.update(&[u8::from(protected_words.is_some())]);
    if let Some(words) = protected_words {
        hasher.update(&words.ranges().len().to_le_bytes());
        for range in words.ranges() {
            hasher.update(&range.start.to_le_bytes());
            hasher.update(&range.end.to_le_bytes());
        }
    }
    hasher.finalize()
}

impl ShardedKey {
    fn new(
        program: &BinaryJoltProgram,
        bytecode: &Bytecode,
        decode: DecodeMode,
        protected_words: Option<&ProtectedWords>,
    ) -> Result<Self, TranspileError> {
        if program.profile() != bytecode.configuration().source_profile() {
            return Err(TranspileError::Identity);
        }
        Ok(Self {
            base: BaseKey::for_binary_program(program, decode, bytecode),
            protected: protected_digest(protected_words),
        })
    }
}

type ShardedSlot = RwLock<Option<Arc<ShardedNodeKernel>>>;

static SHARDED_NODES: LazyLock<RwLock<HashMap<ShardedKey, Arc<ShardedSlot>>>> =
    LazyLock::new(|| RwLock::new(HashMap::new()));

// Compile shards on a private pool so holding SHARDED_NODES or HostNode's
// OnceLock never waits on global Rayon workers that may be waiting on the same key.
static COMPILE_POOL: LazyLock<Result<ThreadPool, String>> = LazyLock::new(|| {
    ThreadPoolBuilder::new()
        .thread_name(|index| format!("jolt-node-cc-{index}"))
        .build()
        .or_else(|_| {
            ThreadPoolBuilder::new()
                .num_threads(1)
                .thread_name(|index| format!("jolt-node-cc-{index}"))
                .build()
        })
        .map_err(|error| error.to_string())
});

pub(super) struct ShardedNodeKernel {
    key: ShardedKey,
    decode: DecodeMode,
    fast: FastNodeProgram,
}

pub(super) fn compile_sharded_cached(
    program: &Arc<BinaryJoltProgram>,
    bytecode: &Bytecode,
    decode: DecodeMode,
    protected_words: Option<ProtectedWords>,
) -> Result<Arc<ShardedNodeKernel>, TranspileError> {
    let key = ShardedKey::new(program, bytecode, decode, protected_words.as_ref())?;
    let slot = {
        let mut cache = SHARDED_NODES
            .write()
            .map_err(|_| TranspileError::Producer)?;
        Arc::clone(cache.entry(key).or_default())
    };
    let mut guard = slot.write().map_err(|_| TranspileError::Producer)?;
    if let Some(kernel) = guard.as_ref() {
        return Ok(Arc::clone(kernel));
    }
    let kernel = Arc::new(build_sharded_kernel(
        key,
        program,
        bytecode,
        decode,
        protected_words,
    )?);
    *guard = Some(Arc::clone(&kernel));
    Ok(kernel)
}

fn build_sharded_kernel(
    key: ShardedKey,
    program: &Arc<BinaryJoltProgram>,
    bytecode: &Bytecode,
    decode: DecodeMode,
    protected_words: Option<ProtectedWords>,
) -> Result<ShardedNodeKernel, TranspileError> {
    let _span = tracing::info_span!("tracer.node.build_sharded_kernel").entered();
    let pool = COMPILE_POOL
        .as_ref()
        .map_err(|error| TranspileError::Compile(error.clone()))?;
    // Spawn and block on an OS channel rather than calling `pool.install`, which
    // yields back to a calling Rayon worker's pool and can re-enter this lock.
    let (tx, rx) = mpsc::sync_channel(1);
    let compile_program = Arc::clone(program);
    let compile_bytecode = Box::new(bytecode.clone());
    pool.spawn(move || {
        let result =
            FastNodeProgram::prepare(&compile_program, &compile_bytecode, decode, protected_words);
        let _ = tx.send(result);
    });
    let fast = rx.recv().map_err(|_| TranspileError::Producer)??;
    Ok(ShardedNodeKernel { key, decode, fast })
}

impl ShardedNodeKernel {
    pub(super) fn execute_keccak_replay(
        &self,
        program: &Arc<BinaryJoltProgram>,
        bytecode: &Bytecode,
        inputs: TraceInputs,
        protected_words: Option<ProtectedWords>,
        max_source_rows: usize,
        capture_witness: bool,
    ) -> Result<(TraceOutput<KeccakTrace>, [u64; MOpcode::ALL.len()], u64), TranspileError> {
        let requested = ShardedKey::new(program, bytecode, self.decode, protected_words.as_ref())?;
        if requested.base != self.key.base {
            return Err(TranspileError::Identity);
        }
        if requested.protected != self.key.protected {
            let kernel = compile_sharded_cached(program, bytecode, self.decode, protected_words)?;
            return kernel.execute_bound(program, inputs, max_source_rows, capture_witness);
        }
        self.execute_bound(program, inputs, max_source_rows, capture_witness)
    }

    pub(super) fn execute_bound(
        &self,
        program: &BinaryJoltProgram,
        inputs: TraceInputs,
        max_source_rows: usize,
        capture_witness: bool,
    ) -> Result<(TraceOutput<KeccakTrace>, [u64; MOpcode::ALL.len()], u64), TranspileError> {
        self.fast
            .execute(program, inputs, max_source_rows, capture_witness)
    }
}

impl FastNodeProgram {
    fn prepare(
        program: &BinaryJoltProgram,
        bytecode: &Bytecode,
        mode: DecodeMode,
        protected: Option<ProtectedWords>,
    ) -> Result<Self, TranspileError> {
        if program.elf_bytes().is_empty() {
            return Err(SourceExecutionError::Trace(TraceError::MissingElfBytes).into());
        }
        let (instructions, memory_init, _, _) =
            crate::decode_with_mode(program.elf_bytes(), &program.profile(), mode)
                .map_err(|error| SourceExecutionError::Trace(TraceError::Program(error)))?;
        NativeBasePlan::Registered(bytecode).bind_fixture(&instructions)?;
        let table =
            SourceTracerBackend::for_bytecode(bytecode, mode).native_table(&instructions)?;
        let _ = code_region(instructions.iter().map(|i| (i.address(), false)), 0)
            .map_err(|error| SourceExecutionError::Trace(TraceError::Preprocessing(error)))?;
        let profile = Configuration::RV64I.with(Addon::M).source_profile();
        for instruction in &instructions {
            let pc = instruction.address();
            let source = instruction.source_instruction();
            let call = table.native_call(instruction);
            if source.row().is_compressed || (!call && !profile.supports_source(source.kind())) {
                return Err(SourceTraceError::UnsupportedInstruction {
                    pc,
                    kind: source.kind(),
                }
                .into());
            }
        }
        let decoded: Vec<_> = instructions
            .into_par_iter()
            .map(|instruction| table.decode(instruction, false))
            .collect();
        let fast_table = FastNodeTable::build(&decoded, bytecode)?;
        let first_pc = bytecode.decoded_rows().first().map_or(0, |row| row.pc);
        Ok(Self {
            source: Arc::new(SourceProgram::from_decoded(decoded, table)),
            table: fast_table,
            memory_init,
            ram_pool: FastRamPool::default(),
            protected,
            lowest_address: bytecode.lowest_address(),
            allow_misaligned: bytecode.configuration().zicclsm(),
            first_pc,
        })
    }

    fn execute(
        &self,
        program: &BinaryJoltProgram,
        inputs: TraceInputs,
        max_source_rows: usize,
        capture_witness: bool,
    ) -> Result<(TraceOutput<KeccakTrace>, [u64; MOpcode::ALL.len()], u64), TranspileError> {
        check_row_bound(max_source_rows)?;
        let device = checked_device(&inputs)?;
        if device.memory_layout.get_lowest_address() != self.lowest_address {
            return Err(TranspileError::Identity);
        }
        let mut lease = self
            .ram_pool
            .checkout(program, inputs, device, &self.memory_init)?;
        {
            let cpu = lease.cpu();
            cpu.ram.source_misaligned_accesses = self.allow_misaligned;
            cpu.ram.source_protected_words.clone_from(&self.protected);
        }

        let mut dimensions = ExecutionDimensions::default();
        let mut regs = [0_u64; 32];
        let mut pc = lease.cpu().read_pc();
        let mut slot = self.table.slot_for_pc(pc).unwrap_or(usize::MAX);
        let mut final_pc = self.first_pc;

        if !capture_witness {
            let mut m_counts = [0_u64; MOpcode::ALL.len()];
            let mut keccaks = Vec::new();
            let mut cold_ports = Vec::new();
            let mut old_dummy = Vec::new();
            let mut second_dummy = Vec::new();
            let mut scratch = port_scratch(0);
            loop {
                let remaining = max_source_rows - dimensions.trace_length;
                let budget = FAST_BATCH_ROWS.min(remaining);
                let more = self.run_fast_batch::<false>(
                    &mut lease,
                    &mut dimensions,
                    &mut regs,
                    &mut pc,
                    &mut slot,
                    budget,
                    &mut old_dummy,
                    &mut second_dummy,
                    &mut keccaks,
                    &mut cold_ports,
                    &mut m_counts,
                    &mut scratch,
                )?;
                final_pc = pc;
                if dimensions.trace_length > max_source_rows
                    || (more && dimensions.trace_length == max_source_rows)
                {
                    return Err(TranspileError::RowLimit(max_source_rows));
                }
                if !more {
                    break;
                }
            }
            let ports = merge_port_cycles(&keccaks, cold_ports);
            let (advice, device) = lease.finish_ok(dimensions.trace_length);
            let trace = KeccakTrace {
                ports,
                ..KeccakTrace::default()
            };
            return Ok((
                TraceOutput::with_dimensions(dimensions, trace, device, None, Some(advice)),
                m_counts,
                final_pc,
            ));
        }

        if max_source_rows > DIRECT_ROW_RESERVE_CAP {
            return Err(TranspileError::TraceLog(
                "native node row bound exceeds direct row slab capacity",
            ));
        }
        let mut rows = Vec::<SourceTraceRow>::new();
        rows.try_reserve_exact(max_source_rows)
            .map_err(|error| TranspileError::Allocation(error.to_string()))?;
        advise_hugepage(&mut rows.spare_capacity_mut()[..max_source_rows]);

        let (result_tx, result_rx) = mpsc::channel();
        let recycle_pool: Mutex<Vec<RecycledSlab>> = Mutex::new(Vec::new());
        let cancelled = AtomicBool::new(false);
        let mut batch_count = 0_usize;
        let mut scratch = port_scratch(0);

        let run_result: Result<(), TranspileError> = run_in_pool(|| {
            rayon::scope(|scope| {
                let mut tail = &mut rows.spare_capacity_mut()[..max_source_rows];
                let mut unused_m = [0_u64; MOpcode::ALL.len()];
                let table = &self.table;

                loop {
                    let start_row = dimensions.trace_length;
                    let remaining = max_source_rows - start_row;
                    let budget = FAST_BATCH_ROWS.min(remaining);
                    let start = BatchBoundary {
                        row: start_row,
                        pc,
                        slot,
                        regs,
                    };
                    let popped = recycle_pool.try_lock().ok().and_then(|mut g| g.pop());
                    let (mut old_words, mut second_words, mut keccaks, mut cold_ports) =
                        match popped {
                            Some(mut slab) => {
                                slab.old_words.clear();
                                slab.second_words.clear();
                                slab.keccaks.clear();
                                slab.cold_ports.clear();
                                (
                                    slab.old_words,
                                    slab.second_words,
                                    slab.keccaks,
                                    slab.cold_ports,
                                )
                            }
                            None => (Vec::new(), Vec::new(), Vec::new(), Vec::new()),
                        };
                    if old_words.capacity() < budget {
                        old_words
                            .try_reserve_exact(budget - old_words.len())
                            .map_err(|error| TranspileError::Allocation(error.to_string()))?;
                    }
                    let more = match self.run_fast_batch::<true>(
                        &mut lease,
                        &mut dimensions,
                        &mut regs,
                        &mut pc,
                        &mut slot,
                        budget,
                        &mut old_words,
                        &mut second_words,
                        &mut keccaks,
                        &mut cold_ports,
                        &mut unused_m,
                        &mut scratch,
                    ) {
                        Ok(more) => more,
                        Err(error) => {
                            cancelled.store(true, Ordering::Relaxed);
                            return Err(error);
                        }
                    };
                    final_pc = pc;
                    let end_row = dimensions.trace_length;
                    if end_row > max_source_rows || (more && end_row == max_source_rows) {
                        cancelled.store(true, Ordering::Relaxed);
                        return Err(TranspileError::RowLimit(max_source_rows));
                    }
                    let span_rows = end_row - start_row;
                    let end = BatchBoundary {
                        row: end_row,
                        pc,
                        slot,
                        regs,
                    };
                    let batch = FastBatch {
                        start,
                        end,
                        old_words,
                        second_words,
                        keccaks,
                        cold_ports,
                    };
                    let ordinal = batch_count;
                    batch_count += 1;
                    let Some((dst, rest)) = tail.split_at_mut_checked(span_rows) else {
                        cancelled.store(true, Ordering::Relaxed);
                        return Err(TranspileError::TraceLog(
                            "native node batch exceeds reserved row slab",
                        ));
                    };
                    tail = rest;
                    let result_tx = result_tx.clone();
                    let recycle_pool = &recycle_pool;
                    let cancelled = &cancelled;
                    scope.spawn(move |_| {
                        let expanded =
                            expand_fast_batch(table, batch, dst, cancelled, recycle_pool);
                        let _ = result_tx.send((ordinal, expanded));
                    });
                    if !more {
                        break;
                    }
                }
                Ok(())
            })
        });
        drop(result_tx);
        let recycled_slabs = recycle_pool.into_inner().unwrap_or_default();
        run_result?;

        let mut expanded: Vec<Option<ExpandedBatch>> = (0..batch_count).map(|_| None).collect();
        for (ordinal, result) in result_rx {
            expanded[ordinal] = Some(result?);
        }
        let mut batches = Vec::with_capacity(batch_count);
        for item in expanded {
            batches.push(item.ok_or(TranspileError::TraceLog(
                "missing expanded native node batch",
            ))?);
        }

        let mut m_counts = [0_u64; MOpcode::ALL.len()];
        let mut written_rows = 0_usize;
        let mut total_seconds = 0_usize;
        let mut total_ports = 0_usize;
        let mut total_gf_pairs = 0_usize;
        let mut total_keccak = 0_usize;
        let mut total_bigint = 0_usize;
        let mut total_gf = 0_usize;
        let mut total_carryless = 0_usize;
        for batch in &batches {
            for (dst, &src) in m_counts.iter_mut().zip(&batch.m_counts) {
                *dst += src;
            }
            written_rows += batch.written_rows;
            total_seconds += batch.second_words.len();
            total_ports += batch.ports.len();
            total_gf_pairs += batch.gf_pairs.len();
            total_keccak += batch.records.keccak.len();
            total_bigint += batch.records.bigint.len();
            total_gf += batch.records.gf.len();
            total_carryless += batch.records.carryless.len();
        }
        if written_rows != dimensions.trace_length {
            return Err(TranspileError::TraceLog(
                "native node batch row count diverged",
            ));
        }
        // SAFETY: every element in `0..written_rows` was initialized by its owning worker.
        unsafe { rows.set_len(written_rows) };

        let mut second_words = Vec::with_capacity(total_seconds);
        let mut bigint = Vec::with_capacity(total_bigint);
        let mut carryless = Vec::with_capacity(total_carryless);
        let mut port_chunks = Vec::with_capacity(batches.len());
        let mut gf_pair_chunks = Vec::with_capacity(batches.len());
        let mut keccak_chunks = Vec::with_capacity(batches.len());
        let mut gf_chunks = Vec::with_capacity(batches.len());
        for mut batch in batches {
            second_words.append(&mut batch.second_words);
            bigint.append(&mut batch.records.bigint);
            carryless.append(&mut batch.records.carryless);
            port_chunks.push(batch.ports);
            gf_pair_chunks.push(batch.gf_pairs);
            keccak_chunks.push(batch.records.keccak);
            gf_chunks.push(batch.records.gf);
        }
        let ((ports, keccak), (gf_pairs, gf)) = rayon::join(
            || {
                rayon::join(
                    || parallel_concat(port_chunks, total_ports),
                    || parallel_concat(keccak_chunks, total_keccak),
                )
            },
            || {
                rayon::join(
                    || parallel_concat(gf_pair_chunks, total_gf_pairs),
                    || {
                        let out = parallel_concat(gf_chunks, total_gf);
                        recycled_slabs.into_par_iter().for_each(drop);
                        out
                    },
                )
            },
        );
        let records = ExecutionRecords {
            bigint,
            keccak,
            gf,
            carryless,
        };

        let (advice, device) = lease.finish_ok(dimensions.trace_length);
        let trace = KeccakTrace {
            rows,
            second_words,
            ports,
            gf_pairs,
            records: Some(records),
        };
        Ok((
            TraceOutput::with_dimensions(dimensions, trace, device, None, Some(advice)),
            m_counts,
            final_pc,
        ))
    }

    #[inline(never)]
    #[expect(
        clippy::too_many_arguments,
        reason = "fast execution loop keeps hot CPU, RAM, and tape cursors in registers"
    )]
    fn run_fast_batch<const CAPTURE_OLD: bool>(
        &self,
        lease: &mut RamLease<'_>,
        dimensions: &mut ExecutionDimensions,
        regs_io: &mut [u64; 32],
        pc_io: &mut u64,
        slot_io: &mut usize,
        budget: usize,
        old_words: &mut Vec<u64>,
        second_words: &mut Vec<FastSecondWord>,
        keccaks: &mut Vec<FastKeccakCall>,
        cold_ports: &mut Vec<PortCycle>,
        m_counts: &mut [u64; MOpcode::ALL.len()],
        scratch: &mut [PortWords; 3],
    ) -> Result<bool, TranspileError> {
        let slots = &self.table.slots;
        let slots_len = slots.len();
        let base = self.table.base;
        let allow_misaligned = self.allow_misaligned;

        let (ram_ptr, ram_bytes, store_floor, ro) = {
            let cpu = lease.cpu();
            let bounds = RamBounds::new(cpu, self.source.table.code_end())?;
            let ro = FastRoRegions::from_device(&cpu.ram.jolt_device);
            let (ram_ptr, _) = cpu.ram.data.native_flat_parts_tracked();
            (ram_ptr, bounds.ram_bytes(), bounds.store_floor, ro)
        };

        // Slot 32 is a dead sink for writes to x0 so regs[0] stays 0 without rewriting it.
        let mut regs = [0_u64; 33];
        regs[..32].copy_from_slice(regs_io);
        regs[0] = 0;
        let mut slot = *slot_io;
        let mut bad_pc = *pc_io;
        let mut rem = budget;
        let start_row = dimensions.trace_length;
        let mut min_ram = u64::MAX;
        let mut max_ram = 0_u64;
        let mut max_written_word = lease.dirty_end;

        let old_base: *mut u64 = if CAPTURE_OLD {
            debug_assert!(old_words.is_empty() && old_words.capacity() >= budget);
            old_words.as_mut_ptr()
        } else {
            std::ptr::null_mut()
        };
        let mut old_ptr = old_base;

        macro_rules! cur_pc {
            () => {
                base + (slot as u64) * 4
            };
        }

        macro_rules! push_old {
            ($val:expr) => {
                if CAPTURE_OLD {
                    // SAFETY: each row emits at most one old word and capacity >= budget.
                    unsafe {
                        old_ptr.write($val);
                        old_ptr = old_ptr.add(1);
                    }
                }
            };
        }

        macro_rules! write_rd {
            ($rd:expr, $val:expr) => {
                // SAFETY: `FastNodeTable::build` enforces `1 <= inst.rd <= 32`.
                unsafe {
                    *regs.get_unchecked_mut($rd) = $val;
                }
            };
        }

        macro_rules! commit_state {
            ($cur_pc:expr) => {
                regs_io.copy_from_slice(&regs[..32]);
                *pc_io = $cur_pc;
                *slot_io = slot;
                dimensions.trace_length = start_row + (budget - rem);
                if min_ram <= max_ram {
                    dimensions.ram_bounds.observe(min_ram);
                    dimensions.ram_bounds.observe(max_ram);
                }
                lease.note_written_end(max_written_word);
                if CAPTURE_OLD {
                    // SAFETY: `old_ptr` advanced by one per memory access, at most `budget`.
                    unsafe {
                        let count = old_ptr.offset_from(old_base) as usize;
                        old_words.set_len(count);
                    }
                }
            };
        }

        macro_rules! step_cold_mem {
            ($inst:expr, $a:expr, $b:expr) => {{
                let pc = cur_pc!();
                let cycle = start_row + (budget - rem);
                let (pre, second, loaded) = self.step_cold_memory(
                    lease,
                    &regs[..32],
                    pc,
                    $inst,
                    $a,
                    $b,
                    &mut min_ram,
                    &mut max_ram,
                    &mut max_written_word,
                )?;
                push_old!(pre);
                if let Some(second_old) = second {
                    second_words.push(FastSecondWord {
                        row: cycle,
                        old: second_old,
                    });
                }
                if let Some(val) = loaded {
                    write_rd!(usize::from($inst.rd), val);
                }
            }};
        }

        macro_rules! jump_relative {
            ($inst:expr, $imm:expr) => {{
                if $imm == 0 && ($inst.flags & SELF_JUMP_CONTINUES == 0) {
                    let pc = cur_pc!();
                    rem -= 1;
                    commit_state!(pc);
                    return Err(SourceTraceError::EndedWithoutHalt { pc }.into());
                }
                if $imm.is_multiple_of(4) {
                    let next = slot.wrapping_add_signed((($imm as i64) >> 2) as isize);
                    if next < slots_len {
                        slot = next;
                    } else {
                        bad_pc = cur_pc!().wrapping_add($imm);
                        slot = usize::MAX;
                    }
                } else {
                    bad_pc = cur_pc!().wrapping_add($imm);
                    slot = usize::MAX;
                }
            }};
        }

        while rem != 0 {
            let Some(&inst) = slots.get(slot) else {
                let cur_pc = if slot == slots_len {
                    base + (slots_len as u64) * 4
                } else {
                    bad_pc
                };
                commit_state!(cur_pc);
                return Err(SourceTraceError::PcOutsideProgram { pc: cur_pc }.into());
            };
            // SAFETY: `FastNodeTable::build` enforces `rs1 < 32`, `rs2 < 32`, and `1 <= rd <= 32`.
            let (a, b) = unsafe {
                (
                    *regs.get_unchecked(usize::from(inst.rs1)),
                    *regs.get_unchecked(usize::from(inst.rs2)),
                )
            };
            let rd = usize::from(inst.rd);
            let imm = i64::from(inst.imm) as u64;

            match inst.op {
                NodeOp::Addi => {
                    write_rd!(rd, a.wrapping_add(imm));
                    slot += 1;
                }
                NodeOp::Add => {
                    write_rd!(rd, a.wrapping_add(b));
                    slot += 1;
                }
                NodeOp::Sub => {
                    write_rd!(rd, a.wrapping_sub(b));
                    slot += 1;
                }
                NodeOp::Ld => {
                    let ea = a.wrapping_add(imm);
                    let off = ea.wrapping_sub(RAM_START_ADDRESS);
                    if off < ram_bytes && ea.is_multiple_of(8) {
                        // SAFETY: `off < ram_bytes` and `ea` is 8-byte aligned.
                        let before = unsafe { *ram_ptr.add((off >> 3) as usize) };
                        push_old!(before);
                        write_rd!(rd, before);
                        min_ram = min_ram.min(ea);
                        max_ram = max_ram.max(ea);
                    } else if let Some(before) =
                        ea.is_multiple_of(8).then(|| ro.load_word(ea)).flatten()
                    {
                        push_old!(before);
                        write_rd!(rd, before);
                        min_ram = min_ram.min(ea);
                        max_ram = max_ram.max(ea);
                    } else {
                        step_cold_mem!(inst, a, b);
                    }
                    slot += 1;
                }
                NodeOp::Sd => {
                    let ea = a.wrapping_add(imm);
                    let off = ea.wrapping_sub(RAM_START_ADDRESS);
                    if off < ram_bytes && ea.is_multiple_of(8) && ea >= store_floor {
                        let idx = (off >> 3) as usize;
                        // SAFETY: `off < ram_bytes`, aligned, and above `store_floor`.
                        let before = unsafe {
                            let ptr = ram_ptr.add(idx);
                            let old = *ptr;
                            *ptr = b;
                            old
                        };
                        push_old!(before);
                        max_written_word = max_written_word.max(idx + 1);
                        min_ram = min_ram.min(ea);
                        max_ram = max_ram.max(ea);
                    } else {
                        step_cold_mem!(inst, a, b);
                    }
                    slot += 1;
                }
                NodeOp::Lw => {
                    let ea = a.wrapping_add(imm);
                    let off = ea.wrapping_sub(RAM_START_ADDRESS);
                    let word_off = ea & 7;
                    let aligned = ea & !7;
                    if off < ram_bytes
                        && word_off <= 4
                        && (allow_misaligned || ea.is_multiple_of(4))
                    {
                        // SAFETY: `off < ram_bytes` and `word_off + 4 <= 8`.
                        let before = unsafe { *ram_ptr.add((off >> 3) as usize) };
                        push_old!(before);
                        write_rd!(rd, ((before >> (word_off * 8)) as u32 as i32 as i64) as u64);
                        min_ram = min_ram.min(aligned);
                        max_ram = max_ram.max(aligned);
                    } else if let Some(before) = (word_off <= 4
                        && (allow_misaligned || ea.is_multiple_of(4)))
                    .then(|| ro.load_word(aligned))
                    .flatten()
                    {
                        push_old!(before);
                        write_rd!(rd, ((before >> (word_off * 8)) as u32 as i32 as i64) as u64);
                        min_ram = min_ram.min(aligned);
                        max_ram = max_ram.max(aligned);
                    } else {
                        step_cold_mem!(inst, a, b);
                    }
                    slot += 1;
                }
                NodeOp::Lwu => {
                    let ea = a.wrapping_add(imm);
                    let off = ea.wrapping_sub(RAM_START_ADDRESS);
                    let word_off = ea & 7;
                    let aligned = ea & !7;
                    if off < ram_bytes
                        && word_off <= 4
                        && (allow_misaligned || ea.is_multiple_of(4))
                    {
                        // SAFETY: `off < ram_bytes` and `word_off + 4 <= 8`.
                        let before = unsafe { *ram_ptr.add((off >> 3) as usize) };
                        push_old!(before);
                        write_rd!(rd, u64::from((before >> (word_off * 8)) as u32));
                        min_ram = min_ram.min(aligned);
                        max_ram = max_ram.max(aligned);
                    } else if let Some(before) = (word_off <= 4
                        && (allow_misaligned || ea.is_multiple_of(4)))
                    .then(|| ro.load_word(aligned))
                    .flatten()
                    {
                        push_old!(before);
                        write_rd!(rd, u64::from((before >> (word_off * 8)) as u32));
                        min_ram = min_ram.min(aligned);
                        max_ram = max_ram.max(aligned);
                    } else {
                        step_cold_mem!(inst, a, b);
                    }
                    slot += 1;
                }
                NodeOp::Lh => {
                    let ea = a.wrapping_add(imm);
                    let off = ea.wrapping_sub(RAM_START_ADDRESS);
                    let word_off = ea & 7;
                    let aligned = ea & !7;
                    if off < ram_bytes && word_off <= 6 && (allow_misaligned || (ea & 1) == 0) {
                        // SAFETY: `off < ram_bytes` and `word_off + 2 <= 8`.
                        let before = unsafe { *ram_ptr.add((off >> 3) as usize) };
                        push_old!(before);
                        write_rd!(rd, ((before >> (word_off * 8)) as u16 as i16 as i64) as u64);
                        min_ram = min_ram.min(aligned);
                        max_ram = max_ram.max(aligned);
                    } else if let Some(before) = (word_off <= 6
                        && (allow_misaligned || (ea & 1) == 0))
                        .then(|| ro.load_word(aligned))
                        .flatten()
                    {
                        push_old!(before);
                        write_rd!(rd, ((before >> (word_off * 8)) as u16 as i16 as i64) as u64);
                        min_ram = min_ram.min(aligned);
                        max_ram = max_ram.max(aligned);
                    } else {
                        step_cold_mem!(inst, a, b);
                    }
                    slot += 1;
                }
                NodeOp::Lhu => {
                    let ea = a.wrapping_add(imm);
                    let off = ea.wrapping_sub(RAM_START_ADDRESS);
                    let word_off = ea & 7;
                    let aligned = ea & !7;
                    if off < ram_bytes && word_off <= 6 && (allow_misaligned || (ea & 1) == 0) {
                        // SAFETY: `off < ram_bytes` and `word_off + 2 <= 8`.
                        let before = unsafe { *ram_ptr.add((off >> 3) as usize) };
                        push_old!(before);
                        write_rd!(rd, u64::from((before >> (word_off * 8)) as u16));
                        min_ram = min_ram.min(aligned);
                        max_ram = max_ram.max(aligned);
                    } else if let Some(before) = (word_off <= 6
                        && (allow_misaligned || (ea & 1) == 0))
                        .then(|| ro.load_word(aligned))
                        .flatten()
                    {
                        push_old!(before);
                        write_rd!(rd, u64::from((before >> (word_off * 8)) as u16));
                        min_ram = min_ram.min(aligned);
                        max_ram = max_ram.max(aligned);
                    } else {
                        step_cold_mem!(inst, a, b);
                    }
                    slot += 1;
                }
                NodeOp::Lb => {
                    let ea = a.wrapping_add(imm);
                    let off = ea.wrapping_sub(RAM_START_ADDRESS);
                    let aligned = ea & !7;
                    if off < ram_bytes {
                        // SAFETY: `off < ram_bytes`.
                        let before = unsafe { *ram_ptr.add((off >> 3) as usize) };
                        push_old!(before);
                        write_rd!(rd, ((before >> ((ea & 7) * 8)) as u8 as i8 as i64) as u64);
                        min_ram = min_ram.min(aligned);
                        max_ram = max_ram.max(aligned);
                    } else if let Some(before) = ro.load_word(aligned) {
                        push_old!(before);
                        write_rd!(rd, ((before >> ((ea & 7) * 8)) as u8 as i8 as i64) as u64);
                        min_ram = min_ram.min(aligned);
                        max_ram = max_ram.max(aligned);
                    } else {
                        step_cold_mem!(inst, a, b);
                    }
                    slot += 1;
                }
                NodeOp::Lbu => {
                    let ea = a.wrapping_add(imm);
                    let off = ea.wrapping_sub(RAM_START_ADDRESS);
                    let aligned = ea & !7;
                    if off < ram_bytes {
                        // SAFETY: `off < ram_bytes`.
                        let before = unsafe { *ram_ptr.add((off >> 3) as usize) };
                        push_old!(before);
                        write_rd!(rd, u64::from((before >> ((ea & 7) * 8)) as u8));
                        min_ram = min_ram.min(aligned);
                        max_ram = max_ram.max(aligned);
                    } else if let Some(before) = ro.load_word(aligned) {
                        push_old!(before);
                        write_rd!(rd, u64::from((before >> ((ea & 7) * 8)) as u8));
                        min_ram = min_ram.min(aligned);
                        max_ram = max_ram.max(aligned);
                    } else {
                        step_cold_mem!(inst, a, b);
                    }
                    slot += 1;
                }
                NodeOp::Sw => {
                    let ea = a.wrapping_add(imm);
                    let off = ea.wrapping_sub(RAM_START_ADDRESS);
                    let word_off = ea & 7;
                    let aligned = ea & !7;
                    if off < ram_bytes
                        && word_off <= 4
                        && (allow_misaligned || ea.is_multiple_of(4))
                        && aligned >= store_floor
                    {
                        let idx = (off >> 3) as usize;
                        // SAFETY: `off < ram_bytes`, in-word, and above `store_floor`.
                        let before = unsafe {
                            let ptr = ram_ptr.add(idx);
                            let old = *ptr;
                            *ptr = AccessWidth::Word.merge(
                                old,
                                word_off,
                                b & AccessWidth::Word.mask(),
                            );
                            old
                        };
                        push_old!(before);
                        max_written_word = max_written_word.max(idx + 1);
                        min_ram = min_ram.min(aligned);
                        max_ram = max_ram.max(aligned);
                    } else {
                        step_cold_mem!(inst, a, b);
                    }
                    slot += 1;
                }
                NodeOp::Sh => {
                    let ea = a.wrapping_add(imm);
                    let off = ea.wrapping_sub(RAM_START_ADDRESS);
                    let word_off = ea & 7;
                    let aligned = ea & !7;
                    if off < ram_bytes
                        && word_off <= 6
                        && (allow_misaligned || ea.is_multiple_of(2))
                        && aligned >= store_floor
                    {
                        let idx = (off >> 3) as usize;
                        // SAFETY: `off < ram_bytes`, in-word, and above `store_floor`.
                        let before = unsafe {
                            let ptr = ram_ptr.add(idx);
                            let old = *ptr;
                            *ptr = AccessWidth::Halfword.merge(
                                old,
                                word_off,
                                b & AccessWidth::Halfword.mask(),
                            );
                            old
                        };
                        push_old!(before);
                        max_written_word = max_written_word.max(idx + 1);
                        min_ram = min_ram.min(aligned);
                        max_ram = max_ram.max(aligned);
                    } else {
                        step_cold_mem!(inst, a, b);
                    }
                    slot += 1;
                }
                NodeOp::Sb => {
                    let ea = a.wrapping_add(imm);
                    let off = ea.wrapping_sub(RAM_START_ADDRESS);
                    let aligned = ea & !7;
                    if off < ram_bytes && aligned >= store_floor {
                        let idx = (off >> 3) as usize;
                        // SAFETY: `off < ram_bytes` and above `store_floor`.
                        let before = unsafe {
                            let ptr = ram_ptr.add(idx);
                            let old = *ptr;
                            *ptr =
                                AccessWidth::Byte.merge(old, ea & 7, b & AccessWidth::Byte.mask());
                            old
                        };
                        push_old!(before);
                        max_written_word = max_written_word.max(idx + 1);
                        min_ram = min_ram.min(aligned);
                        max_ram = max_ram.max(aligned);
                    } else {
                        step_cold_mem!(inst, a, b);
                    }
                    slot += 1;
                }
                NodeOp::Beq => {
                    if a == b {
                        jump_relative!(inst, imm);
                    } else {
                        slot += 1;
                    }
                }
                NodeOp::Bne => {
                    if a != b {
                        jump_relative!(inst, imm);
                    } else {
                        slot += 1;
                    }
                }
                NodeOp::Blt => {
                    if (a as i64) < (b as i64) {
                        jump_relative!(inst, imm);
                    } else {
                        slot += 1;
                    }
                }
                NodeOp::Bge => {
                    if (a as i64) >= (b as i64) {
                        jump_relative!(inst, imm);
                    } else {
                        slot += 1;
                    }
                }
                NodeOp::Bltu => {
                    if a < b {
                        jump_relative!(inst, imm);
                    } else {
                        slot += 1;
                    }
                }
                NodeOp::Bgeu => {
                    if a >= b {
                        jump_relative!(inst, imm);
                    } else {
                        slot += 1;
                    }
                }
                NodeOp::Jal => {
                    write_rd!(rd, cur_pc!().wrapping_add(INSTRUCTION_BYTES));
                    jump_relative!(inst, imm);
                }
                NodeOp::Jalr => {
                    let pc = cur_pc!();
                    let target = a.wrapping_add(imm) & !1;
                    write_rd!(rd, pc.wrapping_add(INSTRUCTION_BYTES));
                    if target == pc && (inst.flags & SELF_JUMP_CONTINUES == 0) {
                        rem -= 1;
                        commit_state!(target);
                        return Err(SourceTraceError::EndedWithoutHalt { pc }.into());
                    }
                    let delta = target.wrapping_sub(base);
                    if delta.is_multiple_of(4) && (delta >> 2) < slots_len as u64 {
                        slot = (delta >> 2) as usize;
                    } else {
                        bad_pc = target;
                        slot = usize::MAX;
                    }
                }
                NodeOp::Lui => {
                    write_rd!(rd, imm);
                    slot += 1;
                }
                NodeOp::Auipc => {
                    write_rd!(rd, cur_pc!().wrapping_add(imm));
                    slot += 1;
                }
                NodeOp::Slti => {
                    write_rd!(rd, u64::from((a as i64) < (imm as i64)));
                    slot += 1;
                }
                NodeOp::Sltiu => {
                    write_rd!(rd, u64::from(a < imm));
                    slot += 1;
                }
                NodeOp::Xori => {
                    write_rd!(rd, a ^ imm);
                    slot += 1;
                }
                NodeOp::Ori => {
                    write_rd!(rd, a | imm);
                    slot += 1;
                }
                NodeOp::Andi => {
                    write_rd!(rd, a & imm);
                    slot += 1;
                }
                NodeOp::Slli => {
                    write_rd!(rd, a << (imm & 63));
                    slot += 1;
                }
                NodeOp::Srli => {
                    write_rd!(rd, a >> (imm & 63));
                    slot += 1;
                }
                NodeOp::Srai => {
                    write_rd!(rd, ((a as i64) >> (imm & 63)) as u64);
                    slot += 1;
                }
                NodeOp::Sll => {
                    write_rd!(rd, a << (b & 63));
                    slot += 1;
                }
                NodeOp::Slt => {
                    write_rd!(rd, u64::from((a as i64) < (b as i64)));
                    slot += 1;
                }
                NodeOp::Sltu => {
                    write_rd!(rd, u64::from(a < b));
                    slot += 1;
                }
                NodeOp::Xor => {
                    write_rd!(rd, a ^ b);
                    slot += 1;
                }
                NodeOp::Srl => {
                    write_rd!(rd, a >> (b & 63));
                    slot += 1;
                }
                NodeOp::Sra => {
                    write_rd!(rd, ((a as i64) >> (b & 63)) as u64);
                    slot += 1;
                }
                NodeOp::Or => {
                    write_rd!(rd, a | b);
                    slot += 1;
                }
                NodeOp::And => {
                    write_rd!(rd, a & b);
                    slot += 1;
                }
                NodeOp::Fence => {
                    slot += 1;
                }
                NodeOp::Addiw => {
                    write_rd!(rd, (a as u32).wrapping_add(imm as u32) as i32 as i64 as u64);
                    slot += 1;
                }
                NodeOp::Slliw => {
                    write_rd!(rd, ((a as u32) << (imm & 31)) as i32 as i64 as u64);
                    slot += 1;
                }
                NodeOp::Srliw => {
                    write_rd!(rd, ((a as u32) >> (imm & 31)) as i32 as i64 as u64);
                    slot += 1;
                }
                NodeOp::Sraiw => {
                    write_rd!(rd, ((a as i32) >> (imm & 31)) as i64 as u64);
                    slot += 1;
                }
                NodeOp::Addw => {
                    write_rd!(rd, (a as u32).wrapping_add(b as u32) as i32 as i64 as u64);
                    slot += 1;
                }
                NodeOp::Subw => {
                    write_rd!(rd, (a as u32).wrapping_sub(b as u32) as i32 as i64 as u64);
                    slot += 1;
                }
                NodeOp::Sllw => {
                    write_rd!(rd, ((a as u32) << (b & 31)) as i32 as i64 as u64);
                    slot += 1;
                }
                NodeOp::Srlw => {
                    write_rd!(rd, ((a as u32) >> (b & 31)) as i32 as i64 as u64);
                    slot += 1;
                }
                NodeOp::Sraw => {
                    write_rd!(rd, ((a as i32) >> (b & 31)) as i64 as u64);
                    slot += 1;
                }
                NodeOp::Mul
                | NodeOp::Mulh
                | NodeOp::Mulhsu
                | NodeOp::Mulhu
                | NodeOp::Div
                | NodeOp::Divu
                | NodeOp::Rem
                | NodeOp::Remu
                | NodeOp::Mulw
                | NodeOp::Divw
                | NodeOp::Divuw
                | NodeOp::Remw
                | NodeOp::Remuw => {
                    if !CAPTURE_OLD && inst.m_index != NO_M_OPCODE {
                        m_counts[usize::from(inst.m_index)] += 1;
                    }
                    write_rd!(rd, eval_rv64m(inst.op, a, b));
                    slot += 1;
                }
                NodeOp::Fmul128 => {
                    let rs1 = usize::from(inst.rs1);
                    let rs2 = usize::from(inst.rs2);
                    // SAFETY: `build` enforces even registers in `2..=30` for GF128 ops.
                    let (left_hi, right_hi) =
                        unsafe { (*regs.get_unchecked(rs1 + 1), *regs.get_unchecked(rs2 + 1)) };
                    let left = u128::from(a) | (u128::from(left_hi) << 64);
                    let right = u128::from(b) | (u128::from(right_hi) << 64);
                    let value = gf128::multiply(left, right);
                    // SAFETY: `rd` is even in `2..=30`.
                    unsafe {
                        *regs.get_unchecked_mut(rd + 1) = (value >> 64) as u64;
                        *regs.get_unchecked_mut(rd) = value as u64;
                    }
                    slot += 1;
                }
                NodeOp::Fmacc128 => {
                    let rs1 = usize::from(inst.rs1);
                    let rs2 = usize::from(inst.rs2);
                    // SAFETY: `build` enforces even registers in `2..=30` for GF128 ops.
                    let (left_hi, right_hi, old_lo, old_hi) = unsafe {
                        (
                            *regs.get_unchecked(rs1 + 1),
                            *regs.get_unchecked(rs2 + 1),
                            *regs.get_unchecked(rd),
                            *regs.get_unchecked(rd + 1),
                        )
                    };
                    let left = u128::from(a) | (u128::from(left_hi) << 64);
                    let right = u128::from(b) | (u128::from(right_hi) << 64);
                    let old = u128::from(old_lo) | (u128::from(old_hi) << 64);
                    let value = gf128::multiply(left, right) ^ old;
                    // SAFETY: `rd` is even in `2..=30`.
                    unsafe {
                        *regs.get_unchecked_mut(rd + 1) = (value >> 64) as u64;
                        *regs.get_unchecked_mut(rd) = value as u64;
                    }
                    slot += 1;
                }
                NodeOp::Fhorner128 => {
                    let rs1 = usize::from(inst.rs1);
                    let rs2 = usize::from(inst.rs2);
                    // SAFETY: `build` enforces even registers in `2..=30` for GF128 ops.
                    let (left_hi, right_hi, old_lo, old_hi) = unsafe {
                        (
                            *regs.get_unchecked(rs1 + 1),
                            *regs.get_unchecked(rs2 + 1),
                            *regs.get_unchecked(rd),
                            *regs.get_unchecked(rd + 1),
                        )
                    };
                    let left = u128::from(a) | (u128::from(left_hi) << 64);
                    let right = u128::from(b) | (u128::from(right_hi) << 64);
                    let old = u128::from(old_lo) | (u128::from(old_hi) << 64);
                    let value = gf128::multiply(old, left) ^ right;
                    // SAFETY: `rd` is even in `2..=30`.
                    unsafe {
                        *regs.get_unchecked_mut(rd + 1) = (value >> 64) as u64;
                        *regs.get_unchecked_mut(rd) = value as u64;
                    }
                    slot += 1;
                }
                NodeOp::Clmul => {
                    let product = carryless_product_fast(a, b);
                    write_rd!(rd, product as u64);
                    slot += 1;
                }
                NodeOp::Clmulh => {
                    let product = carryless_product_fast(a, b);
                    write_rd!(rd, (product >> 64) as u64);
                    slot += 1;
                }
                NodeOp::Clmulr => {
                    let product = carryless_product_fast(a, b);
                    write_rd!(rd, (product >> 63) as u64);
                    slot += 1;
                }
                NodeOp::KeccakF
                | NodeOp::KeccakFXor
                | NodeOp::Sha3_256_64
                | NodeOp::Keccak256_64 => {
                    let flavour = match inst.op {
                        NodeOp::KeccakF => KeccakCall::KeccakF,
                        NodeOp::KeccakFXor => KeccakCall::KeccakFXor,
                        NodeOp::Sha3_256_64 => KeccakCall::Sha3_256_64,
                        NodeOp::Keccak256_64 => KeccakCall::Keccak256_64,
                        _ => unreachable!(),
                    };
                    let cycle = start_row + (budget - rem);
                    if !execute_fast_keccak(
                        flavour,
                        cycle,
                        &regs,
                        ram_ptr,
                        ram_bytes,
                        store_floor,
                        &ro,
                        &mut min_ram,
                        &mut max_ram,
                        &mut max_written_word,
                        keccaks,
                    ) {
                        let port_cycle = self.step_cold_port(
                            lease,
                            &regs[..32],
                            cur_pc!(),
                            inst.index,
                            cycle,
                            scratch,
                            &mut min_ram,
                            &mut max_ram,
                            &mut max_written_word,
                        )?;
                        cold_ports.push(port_cycle);
                    }
                    slot += 1;
                }
                NodeOp::ColdPort => {
                    let cycle = start_row + (budget - rem);
                    let port_cycle = self.step_cold_port(
                        lease,
                        &regs[..32],
                        cur_pc!(),
                        inst.index,
                        cycle,
                        scratch,
                        &mut min_ram,
                        &mut max_ram,
                        &mut max_written_word,
                    )?;
                    cold_ports.push(port_cycle);
                    slot += 1;
                }
                NodeOp::HaltSuccess => {
                    commit_state!(cur_pc!());
                    return Ok(false);
                }
                NodeOp::HaltEbreak => {
                    lease.cpu().ram.jolt_device.panic = true;
                    commit_state!(cur_pc!());
                    return Ok(false);
                }
                NodeOp::Empty => {
                    let pc = cur_pc!();
                    commit_state!(pc);
                    return Err(SourceTraceError::PcOutsideProgram { pc }.into());
                }
                NodeOp::InvalidExtension => {
                    commit_state!(cur_pc!());
                    return Err(TranspileError::TraceLog(
                        "invalid native base extension capture",
                    ));
                }
                NodeOp::InvalidPort => {
                    commit_state!(cur_pc!());
                    return Err(TranspileError::TraceLog("invalid native fixture call site"));
                }
                NodeOp::Unsupported => {
                    let pc = cur_pc!();
                    let decoded = &self.source.instructions[inst.index as usize];
                    let cpu = lease.cpu();
                    if latch_halt(cpu, decoded.kind) {
                        commit_state!(pc);
                        return Ok(false);
                    }
                    commit_state!(pc);
                    return Err(SourceTraceError::UnsupportedInstruction {
                        pc,
                        kind: decoded.kind,
                    }
                    .into());
                }
            }
            rem -= 1;
        }

        let cur_pc = if slot <= slots_len {
            base + (slot as u64) * 4
        } else {
            bad_pc
        };
        if slot < slots_len {
            match slots[slot].op {
                NodeOp::HaltSuccess => {
                    commit_state!(cur_pc);
                    return Ok(false);
                }
                NodeOp::HaltEbreak => {
                    lease.cpu().ram.jolt_device.panic = true;
                    commit_state!(cur_pc);
                    return Ok(false);
                }
                _ => {}
            }
        }
        commit_state!(cur_pc);
        Ok(true)
    }

    #[cold]
    #[inline(never)]
    #[expect(
        clippy::too_many_arguments,
        reason = "cold fallback synchronizes registers and tracks RAM bounds and dirty watermark"
    )]
    fn step_cold_memory(
        &self,
        lease: &mut RamLease<'_>,
        regs: &[u64],
        pc: u64,
        inst: NodeInst,
        a: u64,
        b: u64,
        min_ram: &mut u64,
        max_ram: &mut u64,
        max_written_word: &mut usize,
    ) -> Result<(u64, Option<u64>, Option<u64>), TranspileError> {
        let cpu = lease.cpu();
        for (dst, &src) in cpu.x[..32].iter_mut().zip(regs) {
            *dst = src as i64;
        }
        cpu.update_pc(pc);
        let (access, loaded, second) = self
            .source
            .memory_access_with_second_word(cpu, inst.index, a, b)?;
        let decoded = &self.source.instructions[inst.index as usize];
        if let Some(word) = second {
            let offset = (a.wrapping_add(i64::from(inst.imm) as u64) & 7) as u8;
            let _ = source_kind(decoded.kind, inst.rd & 31)
                .and_then(|kind| RecordType::straddle_ordinal(Pair { kind, offset }))
                .ok_or(SourceTraceError::UnsupportedInstruction {
                    pc,
                    kind: decoded.kind,
                })?;
            *min_ram = (*min_ram).min(word.address);
            *max_ram = (*max_ram).max(word.address);
            if matches!(access, RamAccess::Write(_)) && word.address >= RAM_START_ADDRESS {
                let idx = ((word.address - RAM_START_ADDRESS) >> 3) as usize;
                *max_written_word = (*max_written_word).max(idx + 1);
            }
        }
        let pre = match access {
            RamAccess::Read(read) => {
                *min_ram = (*min_ram).min(read.address);
                *max_ram = (*max_ram).max(read.address);
                read.value
            }
            RamAccess::Write(write) => {
                *min_ram = (*min_ram).min(write.address);
                *max_ram = (*max_ram).max(write.address);
                if write.address >= RAM_START_ADDRESS {
                    let idx = ((write.address - RAM_START_ADDRESS) >> 3) as usize;
                    *max_written_word = (*max_written_word).max(idx + 1);
                }
                write.pre_value
            }
            RamAccess::NoOp => 0,
        };
        let loaded = loaded.filter(|_| inst.flags & HAS_RD != 0 && inst.rd != 32);
        Ok((pre, second.map(|w| w.pre_value), loaded))
    }

    #[cold]
    #[inline(never)]
    #[expect(
        clippy::too_many_arguments,
        reason = "cold port fallback synchronizes CPU state and preserves exact port error checks"
    )]
    fn step_cold_port(
        &self,
        lease: &mut RamLease<'_>,
        regs: &[u64],
        pc: u64,
        index: u32,
        cycle: usize,
        scratch: &mut [PortWords; 3],
        min_ram: &mut u64,
        max_ram: &mut u64,
        max_written_word: &mut usize,
    ) -> Result<PortCycle, TranspileError> {
        let cpu = lease.cpu();
        for (dst, &src) in cpu.x[..32].iter_mut().zip(regs) {
            *dst = src as i64;
        }
        cpu.update_pc(pc);
        cpu.trace_len = cycle;
        let decoded = &self.source.instructions[index as usize];
        let call = decoded
            .port_call()
            .ok_or(SourceTraceError::UnsupportedInstruction {
                pc,
                kind: decoded.kind,
            })?;
        let mut temp_dims = ExecutionDimensions {
            trace_length: cycle,
            ..ExecutionDimensions::default()
        };
        let (payload, written_range) = self.source.execute_port_call(
            cpu,
            &mut temp_dims,
            call,
            decoded.kind,
            scratch,
            PortCapture::Facts,
        )?;
        if let Some(lo) = temp_dims.ram_bounds.min() {
            *min_ram = (*min_ram).min(lo.get());
        }
        if let Some(hi) = temp_dims.ram_bounds.max() {
            *max_ram = (*max_ram).max(hi.get());
        }
        if *written_range.end() >= RAM_START_ADDRESS {
            let idx = ((*written_range.end() - RAM_START_ADDRESS) >> 3) as usize;
            *max_written_word = (*max_written_word).max(idx + 1);
        }
        payload.ok_or(TranspileError::TraceLog("missing native node port payload"))
    }
}

fn run_in_pool<R: Send>(f: impl FnOnce() -> R + Send) -> R {
    if rayon::current_thread_index().is_some() {
        f()
    } else {
        // Move Phase 1 onto a Rayon worker while the caller parks so total runnable threads stay <= pool size.
        let mut out = None;
        rayon::scope(|outer| {
            outer.spawn(|_| {
                out = Some(f());
            });
        });
        out.unwrap_or_else(|| unreachable!("rayon::scope completes spawned work before returning"))
    }
}

fn parallel_concat<T: Send>(mut chunks: Vec<Vec<T>>, total: usize) -> Vec<T> {
    let mut out = Vec::with_capacity(total);
    if total == 0 {
        return out;
    }
    if total < 4096 || chunks.len() <= 1 {
        for mut chunk in chunks {
            out.append(&mut chunk);
        }
        return out;
    }
    if total.saturating_mul(size_of::<T>()) >= (2 << 20) {
        advise_hugepage(&mut out.spare_capacity_mut()[..total]);
    }
    let mut tail = &mut out.spare_capacity_mut()[..total];
    let mut spans = Vec::with_capacity(chunks.len());
    for chunk in &chunks {
        let (span, rest) = tail.split_at_mut(chunk.len());
        spans.push(span);
        tail = rest;
    }
    spans
        .into_par_iter()
        .zip(chunks.par_iter_mut())
        .for_each(|(dst, src)| {
            let len = src.len();
            if len != 0 {
                // SAFETY: `dst` and `src` are disjoint spans of `len` elements; setting `src` len
                // to 0 transfers ownership into `dst` without double-dropping.
                unsafe {
                    std::ptr::copy_nonoverlapping(src.as_ptr(), dst.as_mut_ptr().cast::<T>(), len);
                    src.set_len(0);
                }
            }
        });
    // SAFETY: every disjoint span was initialized from its matching chunk.
    unsafe { out.set_len(total) };
    chunks.into_par_iter().for_each(drop);
    out
}

fn merge_port_cycles(keccaks: &[FastKeccakCall], cold_ports: Vec<PortCycle>) -> Vec<PortCycle> {
    let mut out = Vec::with_capacity(keccaks.len() + cold_ports.len());
    if cold_ports.is_empty() {
        for call in keccaks {
            out.push(call.port_cycle());
        }
        return out;
    }
    let mut ki = 0_usize;
    let mut cold_iter = cold_ports.into_iter().peekable();
    while ki < keccaks.len() || cold_iter.peek().is_some() {
        let take_fast = match cold_iter.peek() {
            Some(cold) => ki < keccaks.len() && keccaks[ki].cycle < cold.cycle,
            None => true,
        };
        if take_fast {
            out.push(keccaks[ki].port_cycle());
            ki += 1;
        } else if let Some(cold) = cold_iter.next() {
            out.push(cold);
        }
    }
    out
}

const KECCAK_RC: [u64; 24] = [
    0x0000_0000_0000_0001,
    0x0000_0000_0000_8082,
    0x8000_0000_0000_808a,
    0x8000_0000_8000_8000,
    0x0000_0000_0000_808b,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8009,
    0x0000_0000_0000_008a,
    0x0000_0000_0000_0088,
    0x0000_0000_8000_8009,
    0x0000_0000_8000_000a,
    0x0000_0000_8000_808b,
    0x8000_0000_0000_008b,
    0x8000_0000_0000_8089,
    0x8000_0000_0000_8003,
    0x8000_0000_0000_8002,
    0x8000_0000_0000_0080,
    0x0000_0000_0000_800a,
    0x8000_0000_8000_000a,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8080,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8008,
];

#[inline(always)]
fn keccak_round(s: &mut [u64; 25], rc: u64) {
    let c0 = s[0] ^ s[5] ^ s[10] ^ s[15] ^ s[20];
    let c1 = s[1] ^ s[6] ^ s[11] ^ s[16] ^ s[21];
    let c2 = s[2] ^ s[7] ^ s[12] ^ s[17] ^ s[22];
    let c3 = s[3] ^ s[8] ^ s[13] ^ s[18] ^ s[23];
    let c4 = s[4] ^ s[9] ^ s[14] ^ s[19] ^ s[24];

    let d0 = c4 ^ c1.rotate_left(1);
    let d1 = c0 ^ c2.rotate_left(1);
    let d2 = c1 ^ c3.rotate_left(1);
    let d3 = c2 ^ c4.rotate_left(1);
    let d4 = c3 ^ c0.rotate_left(1);

    let b0 = s[0] ^ d0;
    let b1 = (s[6] ^ d1).rotate_left(44);
    let b2 = (s[12] ^ d2).rotate_left(43);
    let b3 = (s[18] ^ d3).rotate_left(21);
    let b4 = (s[24] ^ d4).rotate_left(14);

    let b5 = (s[3] ^ d3).rotate_left(28);
    let b6 = (s[9] ^ d4).rotate_left(20);
    let b7 = (s[10] ^ d0).rotate_left(3);
    let b8 = (s[16] ^ d1).rotate_left(45);
    let b9 = (s[22] ^ d2).rotate_left(61);

    let b10 = (s[1] ^ d1).rotate_left(1);
    let b11 = (s[7] ^ d2).rotate_left(6);
    let b12 = (s[13] ^ d3).rotate_left(25);
    let b13 = (s[19] ^ d4).rotate_left(8);
    let b14 = (s[20] ^ d0).rotate_left(18);

    let b15 = (s[4] ^ d4).rotate_left(27);
    let b16 = (s[5] ^ d0).rotate_left(36);
    let b17 = (s[11] ^ d1).rotate_left(10);
    let b18 = (s[17] ^ d2).rotate_left(15);
    let b19 = (s[23] ^ d3).rotate_left(56);

    let b20 = (s[2] ^ d2).rotate_left(62);
    let b21 = (s[8] ^ d3).rotate_left(55);
    let b22 = (s[14] ^ d4).rotate_left(39);
    let b23 = (s[15] ^ d0).rotate_left(41);
    let b24 = (s[21] ^ d1).rotate_left(2);

    s[0] = b0 ^ (!b1 & b2) ^ rc;
    s[1] = b1 ^ (!b2 & b3);
    s[2] = b2 ^ (!b3 & b4);
    s[3] = b3 ^ (!b4 & b0);
    s[4] = b4 ^ (!b0 & b1);

    s[5] = b5 ^ (!b6 & b7);
    s[6] = b6 ^ (!b7 & b8);
    s[7] = b7 ^ (!b8 & b9);
    s[8] = b8 ^ (!b9 & b5);
    s[9] = b9 ^ (!b5 & b6);

    s[10] = b10 ^ (!b11 & b12);
    s[11] = b11 ^ (!b12 & b13);
    s[12] = b12 ^ (!b13 & b14);
    s[13] = b13 ^ (!b14 & b10);
    s[14] = b14 ^ (!b10 & b11);

    s[15] = b15 ^ (!b16 & b17);
    s[16] = b16 ^ (!b17 & b18);
    s[17] = b17 ^ (!b18 & b19);
    s[18] = b18 ^ (!b19 & b15);
    s[19] = b19 ^ (!b15 & b16);

    s[20] = b20 ^ (!b21 & b22);
    s[21] = b21 ^ (!b22 & b23);
    s[22] = b22 ^ (!b23 & b24);
    s[23] = b23 ^ (!b24 & b20);
    s[24] = b24 ^ (!b20 & b21);
}

#[inline]
fn keccak_f1600_split(state: &mut [u64; 25]) -> [u64; 25] {
    for &rc in &KECCAK_RC[..12] {
        keccak_round(state, rc);
    }
    let s12 = *state;
    for &rc in &KECCAK_RC[12..] {
        keccak_round(state, rc);
    }
    s12
}

#[inline(never)]
#[expect(
    clippy::too_many_arguments,
    reason = "outlined Keccak fast path keeps register pressure out of the main instruction loop"
)]
fn execute_fast_keccak(
    flavour: KeccakCall,
    cycle: usize,
    regs: &[u64; 33],
    ram_ptr: *mut u64,
    ram_bytes: u64,
    store_floor: u64,
    ro: &FastRoRegions,
    min_ram: &mut u64,
    max_ram: &mut u64,
    max_written_word: &mut usize,
    out: &mut Vec<FastKeccakCall>,
) -> bool {
    #[cfg(test)]
    if MALFORM_PORT.with(|cell| cell.get().is_some()) {
        return false;
    }
    let check_ram_write = |addr: u64, words: usize| -> Option<usize> {
        if !addr.is_multiple_of(8) || addr < store_floor {
            return None;
        }
        let off = addr.checked_sub(RAM_START_ADDRESS)?;
        let span = (words as u64) * 8;
        if off <= ram_bytes && span <= ram_bytes - off {
            Some((off >> 3) as usize)
        } else {
            None
        }
    };
    let read_port = |addr: u64, dst: &mut [u64]| -> bool {
        if !addr.is_multiple_of(8) {
            return false;
        }
        let span = (dst.len() as u64) * 8;
        if let Some(off) = addr.checked_sub(RAM_START_ADDRESS) {
            if off <= ram_bytes && span <= ram_bytes - off {
                let idx = (off >> 3) as usize;
                // SAFETY: `off + span <= ram_bytes` and `addr` is 8-byte aligned.
                let slice = unsafe { std::slice::from_raw_parts(ram_ptr.add(idx), dst.len()) };
                dst.copy_from_slice(slice);
                return true;
            }
            return false;
        }
        ro.read_words(addr, dst)
    };

    let mut state = [0_u64; 25];
    let mut pre0 = [0_u64; 25];
    let mut pre1 = [0_u64; 17];
    let mut deltas = [0_u64; 25];
    let addrs: [u64; 3];
    let write_idx: usize;
    let write_words: usize;

    match flavour {
        KeccakCall::KeccakF => {
            let a0 = regs[10];
            let Some(idx0) = check_ram_write(a0, 25) else {
                return false;
            };
            // SAFETY: `check_ram_write(a0, 25)` verified `[idx0..idx0+25]` is in RAM and >= store_floor.
            let slice0 = unsafe { std::slice::from_raw_parts(ram_ptr.add(idx0), 25) };
            pre0.copy_from_slice(slice0);
            state.copy_from_slice(&pre0);
            *min_ram = (*min_ram).min(a0);
            *max_ram = (*max_ram).max(a0 + 24 * 8);
            addrs = [a0, 0, 0];
            write_idx = idx0;
            write_words = 25;
        }
        KeccakCall::KeccakFXor => {
            let a0 = regs[10];
            let a1 = regs[11];
            let Some(idx0) = check_ram_write(a0, 25) else {
                return false;
            };
            if !read_port(a1, &mut pre1) {
                return false;
            }
            // SAFETY: `check_ram_write(a0, 25)` verified `[idx0..idx0+25]` is in RAM.
            let slice0 = unsafe { std::slice::from_raw_parts(ram_ptr.add(idx0), 25) };
            pre0.copy_from_slice(slice0);
            for ((dst, &a), &b) in state.iter_mut().zip(&pre0).zip(&pre1) {
                *dst = a ^ b;
            }
            state[17..25].copy_from_slice(&pre0[17..25]);
            *min_ram = (*min_ram).min(a0).min(a1);
            *max_ram = (*max_ram).max(a0 + 24 * 8).max(a1 + 16 * 8);
            addrs = [a0, a1, 0];
            write_idx = idx0;
            write_words = 25;
        }
        KeccakCall::Sha3_256_64 | KeccakCall::Keccak256_64 => {
            let a0 = regs[10];
            let a1 = regs[11];
            let a2 = regs[12];
            let Some(idx2) = check_ram_write(a2, 4) else {
                return false;
            };
            if !read_port(a0, &mut pre0[0..4]) || !read_port(a1, &mut pre0[4..8]) {
                return false;
            }
            // SAFETY: `check_ram_write(a2, 4)` verified `[idx2..idx2+4]` is in RAM.
            let slice2 = unsafe { std::slice::from_raw_parts(ram_ptr.add(idx2), 4) };
            pre0[8..12].copy_from_slice(slice2);
            state[0..8].copy_from_slice(&pre0[0..8]);
            state[8] = flavour.initialization_constant(8);
            state[16] = flavour.initialization_constant(16);
            *min_ram = (*min_ram).min(a0).min(a1).min(a2);
            *max_ram = (*max_ram).max(a0 + 24).max(a1 + 24).max(a2 + 24);
            addrs = [a0, a1, a2];
            write_idx = idx2;
            write_words = 4;
        }
    }

    let s12 = keccak_f1600_split(&mut state);
    // SAFETY: `write_idx..write_idx+write_words` was validated by `check_ram_write`.
    let dst = unsafe { std::slice::from_raw_parts_mut(ram_ptr.add(write_idx), write_words) };
    dst.copy_from_slice(&state[..write_words]);
    *max_written_word = (*max_written_word).max(write_idx + write_words);

    let pre_written = if write_words == 25 {
        &pre0[..25]
    } else {
        &pre0[8..12]
    };
    for ((dst, &pre), &post) in deltas.iter_mut().zip(pre_written).zip(&state) {
        *dst = pre ^ post;
    }

    out.push(FastKeccakCall {
        cycle,
        flavour,
        addrs,
        s12,
        pre0,
        pre1,
        deltas,
    });
    true
}

#[inline(always)]
fn carryless_product_fast(left: u64, right: u64) -> u128 {
    #[cfg(all(target_arch = "x86_64", target_feature = "pclmulqdq"))]
    {
        use std::arch::x86_64::{
            _mm_clmulepi64_si128, _mm_cvtsi128_si64, _mm_set_epi64x, _mm_srli_si128,
        };
        // SAFETY: `target_feature = "pclmulqdq"` is verified at compile time.
        unsafe {
            let a = _mm_set_epi64x(0, left as i64);
            let b = _mm_set_epi64x(0, right as i64);
            let p = _mm_clmulepi64_si128::<0x00>(a, b);
            let lo = _mm_cvtsi128_si64(p) as u64;
            let hi = _mm_cvtsi128_si64(_mm_srli_si128::<8>(p)) as u64;
            u128::from(lo) | (u128::from(hi) << 64)
        }
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "pclmulqdq")))]
    {
        carryless_product(left, right)
    }
}

#[inline(always)]
fn eval_rv64m(op: NodeOp, a: u64, b: u64) -> u64 {
    match op {
        NodeOp::Mul => a.wrapping_mul(b),
        NodeOp::Mulh => ((i128::from(a as i64) * i128::from(b as i64)) >> 64) as u64,
        NodeOp::Mulhsu => ((i128::from(a as i64) * i128::from(b)) >> 64) as u64,
        NodeOp::Mulhu => ((u128::from(a) * u128::from(b)) >> 64) as u64,
        NodeOp::Div => {
            if b == 0 {
                u64::MAX
            } else if b == u64::MAX {
                0_u64.wrapping_sub(a)
            } else {
                ((a as i64) / (b as i64)) as u64
            }
        }
        NodeOp::Divu => a.checked_div(b).unwrap_or(u64::MAX),
        NodeOp::Rem => {
            if b == 0 {
                a
            } else if b == u64::MAX {
                0
            } else {
                ((a as i64) % (b as i64)) as u64
            }
        }
        NodeOp::Remu => a.checked_rem(b).unwrap_or(a),
        NodeOp::Mulw => (a as u32).wrapping_mul(b as u32) as i32 as i64 as u64,
        NodeOp::Divw => i64::from(a as i32)
            .checked_div(i64::from(b as i32))
            .map_or(u64::MAX, |q| q as i32 as i64 as u64),
        NodeOp::Divuw => (a as u32)
            .checked_div(b as u32)
            .map_or(u64::MAX, |q| q as i32 as i64 as u64),
        NodeOp::Remw => i64::from(a as i32)
            .checked_rem(i64::from(b as i32))
            .map_or(i64::from(a as i32) as u64, |r| r as i32 as i64 as u64),
        NodeOp::Remuw => (a as u32)
            .checked_rem(b as u32)
            .map_or((a as u32) as i32 as i64 as u64, |r| r as i32 as i64 as u64),
        _ => unreachable!("eval_rv64m called with non-M opcode"),
    }
}

#[inline(never)]
fn expand_fast_batch(
    table: &FastNodeTable,
    mut batch: FastBatch,
    dst: &mut [MaybeUninit<SourceTraceRow>],
    cancelled: &AtomicBool,
    recycle_pool: &Mutex<Vec<RecycledSlab>>,
) -> Result<ExpandedBatch, SourceExecutionError> {
    if cancelled.load(Ordering::Relaxed) {
        return Ok(ExpandedBatch {
            written_rows: 0,
            second_words: Vec::new(),
            ports: Vec::new(),
            gf_pairs: Vec::new(),
            records: ExecutionRecords::default(),
            m_counts: [0; MOpcode::ALL.len()],
        });
    }
    let span_rows = batch
        .end
        .row
        .checked_sub(batch.start.row)
        .ok_or(TraceError::Backend(
            "native node batch has inverted source rows",
        ))?;
    if dst.len() != span_rows {
        return Err(TraceError::Backend("native node direct slice length mismatch").into());
    }

    let slots = &table.slots;
    let slots_len = slots.len();
    let base = table.base;
    let mut regs = [0_u64; 33];
    regs[..32].copy_from_slice(&batch.start.regs);
    regs[0] = 0;
    let mut slot = batch.start.slot;
    let mut cur_pc = batch.start.pc;
    let mut cycle = batch.start.row;
    let old_words = batch.old_words.as_slice();
    let mut old_idx = 0_usize;
    let second_in = batch.second_words.as_slice();
    let mut second_idx = 0_usize;

    let mut second_out = Vec::with_capacity(second_in.len());
    let mut gf_pairs = Vec::new();
    let mut gf_records = Vec::new();
    let mut carryless_records = Vec::new();
    let mut m_counts = [0_u64; MOpcode::ALL.len()];

    macro_rules! next_old {
        () => {{
            let Some(&w) = old_words.get(old_idx) else {
                return Err(TraceError::Backend("native node log ended inside a row").into());
            };
            old_idx += 1;
            w
        }};
    }

    macro_rules! next_second {
        ($row:expr) => {{
            let Some(&sw) = second_in.get(second_idx).filter(|sw| sw.row == $row) else {
                return Err(TraceError::Backend("native node straddle missing second word").into());
            };
            second_idx += 1;
            sw.old
        }};
    }

    macro_rules! write_rd {
        ($rd:expr, $val:expr) => {
            // SAFETY: `FastNodeTable::build` enforces `1 <= inst.rd <= 32`.
            unsafe {
                *regs.get_unchecked_mut($rd) = $val;
            }
        };
    }

    macro_rules! jump_slot {
        ($next_pc:expr, $imm:expr) => {{
            if $imm.is_multiple_of(4) {
                let next = slot.wrapping_add_signed((($imm as i64) >> 2) as isize);
                slot = if next < slots_len { next } else { usize::MAX };
            } else {
                let delta = $next_pc.wrapping_sub(base);
                slot = if delta.is_multiple_of(4) && (delta >> 2) < slots_len as u64 {
                    (delta >> 2) as usize
                } else {
                    usize::MAX
                };
            }
        }};
    }

    for out_slot in dst.iter_mut() {
        let Some(&inst) = slots.get(slot) else {
            return Err(SourceTraceError::PcOutsideProgram { pc: cur_pc }.into());
        };
        let pc = base + (slot as u64) * 4;
        let rd = usize::from(inst.rd);
        let arch_rd = inst.rd & 31;
        // SAFETY: `FastNodeTable::build` enforces `rs1 < 32`, `rs2 < 32`, and `arch_rd < 32`.
        let (a, b, rd_pre) = unsafe {
            (
                *regs.get_unchecked(usize::from(inst.rs1)),
                *regs.get_unchecked(usize::from(inst.rs2)),
                *regs.get_unchecked(usize::from(arch_rd)),
            )
        };
        let imm = i64::from(inst.imm) as u64;
        let mut next_pc = pc.wrapping_add(INSTRUCTION_BYTES);
        let mut ram_access = RamAccess::NoOp;

        match inst.op {
            NodeOp::Addi => {
                write_rd!(rd, a.wrapping_add(imm));
                slot += 1;
            }
            NodeOp::Add => {
                write_rd!(rd, a.wrapping_add(b));
                slot += 1;
            }
            NodeOp::Sub => {
                write_rd!(rd, a.wrapping_sub(b));
                slot += 1;
            }
            NodeOp::Lb
            | NodeOp::Lbu
            | NodeOp::Lh
            | NodeOp::Lhu
            | NodeOp::Lw
            | NodeOp::Lwu
            | NodeOp::Ld => {
                let width = match inst.op {
                    NodeOp::Lb | NodeOp::Lbu => AccessWidth::Byte,
                    NodeOp::Lh | NodeOp::Lhu => AccessWidth::Halfword,
                    NodeOp::Lw | NodeOp::Lwu => AccessWidth::Word,
                    NodeOp::Ld => AccessWidth::Doubleword,
                    _ => unreachable!(),
                };
                let ea = a.wrapping_add(imm);
                let old = next_old!();
                let off = ea & 7;
                let second = if off + u64::from(width.bytes()) > 8 {
                    let sw = next_second!(cycle);
                    second_out.push(SecondWord {
                        row: cycle as u64,
                        pre_value: sw,
                        post_value: sw,
                    });
                    Some(sw)
                } else {
                    None
                };
                let raw = width.extract(old, off, second);
                let value = match inst.op {
                    NodeOp::Lb => (raw as u8 as i8 as i64) as u64,
                    NodeOp::Lh => (raw as u16 as i16 as i64) as u64,
                    NodeOp::Lw => (raw as u32 as i32 as i64) as u64,
                    _ => raw,
                };
                write_rd!(rd, value);
                ram_access = RamAccess::Read(RamRead {
                    address: ea & !7,
                    value: old,
                });
                slot += 1;
            }
            NodeOp::Sb | NodeOp::Sh | NodeOp::Sw | NodeOp::Sd => {
                let width = match inst.op {
                    NodeOp::Sb => AccessWidth::Byte,
                    NodeOp::Sh => AccessWidth::Halfword,
                    NodeOp::Sw => AccessWidth::Word,
                    NodeOp::Sd => AccessWidth::Doubleword,
                    _ => unreachable!(),
                };
                let ea = a.wrapping_add(imm);
                let old = next_old!();
                let off = ea & 7;
                let second = if off + u64::from(width.bytes()) > 8 {
                    Some(next_second!(cycle))
                } else {
                    None
                };
                let (write, second_write) = width.store_records(ea, b, old, second);
                if let Some(second_write) = second_write {
                    second_out.push(SecondWord {
                        row: cycle as u64,
                        pre_value: second_write.pre_value,
                        post_value: second_write.post_value,
                    });
                }
                ram_access = RamAccess::Write(write);
                slot += 1;
            }
            NodeOp::Beq => {
                if a == b {
                    next_pc = pc.wrapping_add(imm);
                    jump_slot!(next_pc, imm);
                } else {
                    slot += 1;
                }
            }
            NodeOp::Bne => {
                if a != b {
                    next_pc = pc.wrapping_add(imm);
                    jump_slot!(next_pc, imm);
                } else {
                    slot += 1;
                }
            }
            NodeOp::Blt => {
                if (a as i64) < (b as i64) {
                    next_pc = pc.wrapping_add(imm);
                    jump_slot!(next_pc, imm);
                } else {
                    slot += 1;
                }
            }
            NodeOp::Bge => {
                if (a as i64) >= (b as i64) {
                    next_pc = pc.wrapping_add(imm);
                    jump_slot!(next_pc, imm);
                } else {
                    slot += 1;
                }
            }
            NodeOp::Bltu => {
                if a < b {
                    next_pc = pc.wrapping_add(imm);
                    jump_slot!(next_pc, imm);
                } else {
                    slot += 1;
                }
            }
            NodeOp::Bgeu => {
                if a >= b {
                    next_pc = pc.wrapping_add(imm);
                    jump_slot!(next_pc, imm);
                } else {
                    slot += 1;
                }
            }
            NodeOp::Jal => {
                next_pc = pc.wrapping_add(imm);
                write_rd!(rd, pc.wrapping_add(INSTRUCTION_BYTES));
                jump_slot!(next_pc, imm);
            }
            NodeOp::Jalr => {
                next_pc = a.wrapping_add(imm) & !1;
                write_rd!(rd, pc.wrapping_add(INSTRUCTION_BYTES));
                let delta = next_pc.wrapping_sub(base);
                slot = if delta.is_multiple_of(4) && (delta >> 2) < slots_len as u64 {
                    (delta >> 2) as usize
                } else {
                    usize::MAX
                };
            }
            NodeOp::Lui => {
                write_rd!(rd, imm);
                slot += 1;
            }
            NodeOp::Auipc => {
                write_rd!(rd, pc.wrapping_add(imm));
                slot += 1;
            }
            NodeOp::Slti => {
                write_rd!(rd, u64::from((a as i64) < (imm as i64)));
                slot += 1;
            }
            NodeOp::Sltiu => {
                write_rd!(rd, u64::from(a < imm));
                slot += 1;
            }
            NodeOp::Xori => {
                write_rd!(rd, a ^ imm);
                slot += 1;
            }
            NodeOp::Ori => {
                write_rd!(rd, a | imm);
                slot += 1;
            }
            NodeOp::Andi => {
                write_rd!(rd, a & imm);
                slot += 1;
            }
            NodeOp::Slli => {
                write_rd!(rd, a << (imm & 63));
                slot += 1;
            }
            NodeOp::Srli => {
                write_rd!(rd, a >> (imm & 63));
                slot += 1;
            }
            NodeOp::Srai => {
                write_rd!(rd, ((a as i64) >> (imm & 63)) as u64);
                slot += 1;
            }
            NodeOp::Sll => {
                write_rd!(rd, a << (b & 63));
                slot += 1;
            }
            NodeOp::Slt => {
                write_rd!(rd, u64::from((a as i64) < (b as i64)));
                slot += 1;
            }
            NodeOp::Sltu => {
                write_rd!(rd, u64::from(a < b));
                slot += 1;
            }
            NodeOp::Xor => {
                write_rd!(rd, a ^ b);
                slot += 1;
            }
            NodeOp::Srl => {
                write_rd!(rd, a >> (b & 63));
                slot += 1;
            }
            NodeOp::Sra => {
                write_rd!(rd, ((a as i64) >> (b & 63)) as u64);
                slot += 1;
            }
            NodeOp::Or => {
                write_rd!(rd, a | b);
                slot += 1;
            }
            NodeOp::And => {
                write_rd!(rd, a & b);
                slot += 1;
            }
            NodeOp::Fence => {
                slot += 1;
            }
            NodeOp::Addiw => {
                write_rd!(rd, (a as u32).wrapping_add(imm as u32) as i32 as i64 as u64);
                slot += 1;
            }
            NodeOp::Slliw => {
                write_rd!(rd, ((a as u32) << (imm & 31)) as i32 as i64 as u64);
                slot += 1;
            }
            NodeOp::Srliw => {
                write_rd!(rd, ((a as u32) >> (imm & 31)) as i32 as i64 as u64);
                slot += 1;
            }
            NodeOp::Sraiw => {
                write_rd!(rd, ((a as i32) >> (imm & 31)) as i64 as u64);
                slot += 1;
            }
            NodeOp::Addw => {
                write_rd!(rd, (a as u32).wrapping_add(b as u32) as i32 as i64 as u64);
                slot += 1;
            }
            NodeOp::Subw => {
                write_rd!(rd, (a as u32).wrapping_sub(b as u32) as i32 as i64 as u64);
                slot += 1;
            }
            NodeOp::Sllw => {
                write_rd!(rd, ((a as u32) << (b & 31)) as i32 as i64 as u64);
                slot += 1;
            }
            NodeOp::Srlw => {
                write_rd!(rd, ((a as u32) >> (b & 31)) as i32 as i64 as u64);
                slot += 1;
            }
            NodeOp::Sraw => {
                write_rd!(rd, ((a as i32) >> (b & 31)) as i64 as u64);
                slot += 1;
            }
            NodeOp::Mul
            | NodeOp::Mulh
            | NodeOp::Mulhsu
            | NodeOp::Mulhu
            | NodeOp::Div
            | NodeOp::Divu
            | NodeOp::Rem
            | NodeOp::Remu
            | NodeOp::Mulw
            | NodeOp::Divw
            | NodeOp::Divuw
            | NodeOp::Remw
            | NodeOp::Remuw => {
                if inst.m_index != NO_M_OPCODE {
                    m_counts[usize::from(inst.m_index)] += 1;
                }
                write_rd!(rd, eval_rv64m(inst.op, a, b));
                slot += 1;
            }
            NodeOp::Fmul128 | NodeOp::Fmacc128 | NodeOp::Fhorner128 => {
                let rs1 = usize::from(inst.rs1);
                let rs2 = usize::from(inst.rs2);
                // SAFETY: `build` enforces even registers in `2..=30` for GF128 ops.
                let (rs1_hi, rs2_hi, rd_hi_pre) = unsafe {
                    (
                        *regs.get_unchecked(rs1 + 1),
                        *regs.get_unchecked(rs2 + 1),
                        *regs.get_unchecked(rd + 1),
                    )
                };
                let left = u128::from(a) | (u128::from(rs1_hi) << 64);
                let right = u128::from(b) | (u128::from(rs2_hi) << 64);
                let old = u128::from(rd_pre) | (u128::from(rd_hi_pre) << 64);
                let (flavour, value) = match inst.op {
                    NodeOp::Fmul128 => (
                        BinaryMultiply::Fmul128.flavour(),
                        gf128::multiply(left, right),
                    ),
                    NodeOp::Fmacc128 => (
                        BinaryMultiply::Fmacc128.flavour(),
                        gf128::multiply(left, right) ^ old,
                    ),
                    NodeOp::Fhorner128 => (
                        BinaryMultiply::Fhorner128.flavour(),
                        gf128::multiply(old, left) ^ right,
                    ),
                    _ => unreachable!(),
                };
                let rd_hi_post = (value >> 64) as u64;
                let pair = GfPairWords {
                    cycle: cycle as u64,
                    rs1_hi,
                    rs2_hi,
                    rd_hi_pre,
                    rd_hi_post,
                };
                gf_pairs.push(pair);
                gf_records.push(GfRecord::from_pair(flavour, &pair).map_err(|_| {
                    TraceError::Backend("native node GF record construction failed")
                })?);
                // SAFETY: `rd` is even in `2..=30`.
                unsafe {
                    *regs.get_unchecked_mut(rd + 1) = rd_hi_post;
                    *regs.get_unchecked_mut(rd) = value as u64;
                }
                slot += 1;
            }
            NodeOp::Clmul | NodeOp::Clmulh | NodeOp::Clmulr => {
                let product = carryless_product_fast(a, b);
                let (flavour, result) = match inst.op {
                    NodeOp::Clmul => (BinaryMultiply::Clmul.flavour(), product as u64),
                    NodeOp::Clmulh => (BinaryMultiply::Clmulh.flavour(), (product >> 64) as u64),
                    NodeOp::Clmulr => (BinaryMultiply::Clmulr.flavour(), (product >> 63) as u64),
                    _ => unreachable!(),
                };
                if arch_rd != 0 {
                    carryless_records.push(
                        CarrylessRecord::from_product(cycle as u64, flavour, product).map_err(
                            |_| {
                                TraceError::Backend(
                                    "native node carryless record construction failed",
                                )
                            },
                        )?,
                    );
                }
                write_rd!(rd, result);
                slot += 1;
            }
            NodeOp::KeccakF
            | NodeOp::KeccakFXor
            | NodeOp::Sha3_256_64
            | NodeOp::Keccak256_64
            | NodeOp::ColdPort => {
                slot += 1;
            }
            NodeOp::Empty
            | NodeOp::HaltSuccess
            | NodeOp::HaltEbreak
            | NodeOp::InvalidExtension
            | NodeOp::InvalidPort
            | NodeOp::Unsupported => {
                return Err(
                    TraceError::Backend("unexpected terminal op inside native node batch").into(),
                );
            }
        }

        // SAFETY: `arch_rd = inst.rd & 31 < 32`, and `regs[0] == 0` when `HAS_RD == 0`.
        let rd_post = unsafe { *regs.get_unchecked(usize::from(arch_rd)) };
        let _ = out_slot.write(SourceTraceRow::new(
            inst.index,
            pc,
            next_pc,
            RegisterState {
                rs1: (inst.flags & HAS_RS1 != 0).then_some(RegisterRead {
                    register: inst.rs1,
                    value: a,
                }),
                rs2: (inst.flags & HAS_RS2 != 0).then_some(RegisterRead {
                    register: inst.rs2,
                    value: b,
                }),
                rd: (inst.flags & HAS_RD != 0).then_some(RegisterWrite {
                    register: arch_rd,
                    pre_value: rd_pre,
                    post_value: rd_post,
                }),
            },
            ram_access,
        ));
        cur_pc = next_pc;
        cycle += 1;
    }

    if old_idx != old_words.len()
        || second_idx != second_in.len()
        || cycle != batch.end.row
        || cur_pc != batch.end.pc
        || regs[..32] != batch.end.regs
    {
        return Err(TraceError::Backend("native node log differs from its next checkpoint").into());
    }

    let total_ports = batch.keccaks.len() + batch.cold_ports.len();
    let mut ports = Vec::with_capacity(total_ports);
    let mut keccak_records = Vec::with_capacity(total_ports);
    let mut bigint_records = Vec::new();
    if batch.cold_ports.is_empty() {
        for call in &batch.keccaks {
            keccak_records.push(call.record());
            ports.push(call.port_cycle());
        }
    } else {
        let mut ki = 0_usize;
        let mut cold_iter = batch.cold_ports.drain(..).peekable();
        while ki < batch.keccaks.len() || cold_iter.peek().is_some() {
            let take_fast = match cold_iter.peek() {
                Some(cold) => ki < batch.keccaks.len() && batch.keccaks[ki].cycle < cold.cycle,
                None => true,
            };
            if take_fast {
                let call = &batch.keccaks[ki];
                keccak_records.push(call.record());
                ports.push(call.port_cycle());
                ki += 1;
            } else if let Some(call) = cold_iter.next() {
                match call.call {
                    PortCall::Keccak(_) => {
                        keccak_records.push(KeccakRecord::from_cycle(&call).map_err(|_| {
                            TraceError::Backend("native node Keccak port call failed validation")
                        })?);
                    }
                    PortCall::Bigint(flavour) => {
                        let input = BigintCallRecord::input(flavour, &call.ports).ok_or(
                            TraceError::Backend(
                                "native node bigint port call has invalid operands",
                            ),
                        )?;
                        let outputs = BigintOutputs::from_words(flavour, input).map_err(|_| {
                            TraceError::Backend("native node bigint port call failed evaluation")
                        })?;
                        bigint_records.push(BigintCallRecord {
                            flavour,
                            cycle: call.cycle,
                            outputs,
                        });
                    }
                }
                ports.push(call);
            }
        }
    }

    // Retain every completed slab until `scope` finishes so workers never call `munmap`
    // (`mmap_lock` writer + TLB shootdown) while sibling workers page-fault `rows`.
    if let Ok(mut guard) = recycle_pool.lock() {
        guard.push(RecycledSlab {
            old_words: batch.old_words,
            second_words: batch.second_words,
            keccaks: batch.keccaks,
            cold_ports: batch.cold_ports,
        });
    }

    Ok(ExpandedBatch {
        written_rows: span_rows,
        second_words: second_out,
        ports,
        gf_pairs,
        records: ExecutionRecords {
            bigint: bigint_records,
            keccak: keccak_records,
            gf: gf_records,
            carryless: carryless_records,
        },
        m_counts,
    })
}

#[cfg(test)]
mod tests {
    use binary_jolt_arith::records::KeccakRecord;

    use super::keccak_f1600_split;

    // keep: (c) unrolled Keccak-f matches KeccakRecord::permutation at rounds 12 and 24
    #[test]
    fn fast_keccak_matches_reference_permutation() {
        let mut x = 0x9e37_79b9_7f4a_7c15_u64;
        for _ in 0..16 {
            let mut input32 = [0_u64; 32];
            for lane in &mut input32[..25] {
                x = x.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
                *lane = x;
            }
            let (ref_s12, ref_out) = KeccakRecord::permutation(input32);
            let mut fast_state = [0_u64; 25];
            fast_state.copy_from_slice(&input32[..25]);
            let fast_s12 = keccak_f1600_split(&mut fast_state);
            assert_eq!(fast_s12, ref_s12[..25]);
            assert_eq!(fast_state, ref_out[..25]);
        }
    }
}
