//! Count executed source rows by instruction, class, guest function and crate.
//!
//! ```sh
//! cargo build --locked --profile gpu-bench -p binary-jolt-prover --features test-utils --example row_census
//! "${CARGO_TARGET_DIR:-target}/gpu-bench/examples/row_census" ELF --profile-mask 63 --jeth INPUT.bin
//! ```
//!
//! Sample output (first three lines from block 26437503 on `jeth-xbigint.elf`):
//!
//! ```json
//! {
//!   "profile_mask": 63,
//!   "rows": 256848334,
//! ```
//!
//! Use `--jeth` with the unframed block input and a jeth ELF linked for the
//! Ethereum block memory layout. For other guests, pass `--input FILE` to supply
//! raw public input, and `--public-memory INPUT,OUTPUT,STACK,HEAP` to match a
//! public-input ELF's byte limits without advice.
//! Pass `--top N` (default 40) to bound the guest function list, and `--log-t N`
//! to add per-chunk class counts over consecutive `2^N` source-row windows.
//!
//! Every executed guest instruction (including Keccak and Xbigint port calls,
//! Xgf128 register-pair multiplies, Zbc carryless multiplies, and Zicclsm
//! straddling accesses) emits one source row, so `rows` matches
//! `segment_scout --producer interpreter` for the same ELF, mask, and input.

use std::{
    borrow::Cow,
    cmp::Reverse,
    collections::{BTreeMap, BTreeSet, HashMap},
    env,
    error::Error,
    ffi::OsString,
    fs,
    io::{self, Write},
    num::NonZeroUsize,
    path::PathBuf,
};

use binary_jolt_arith::Configuration;
use binary_jolt_isa::{
    bigint_from_key, decode_elf_instructions_with_mode, BigintOperation, BinaryMultiply,
    DecodeMode, KeccakCall,
};
use binary_jolt_recursion::ethblock_memory::ETHEREUM_BLOCK_MEMORY;
use binary_jolt_trace::preprocess_with_configuration;
use binary_jolt_tracer::{SourceChunk, SourceChunkSink, SourceTracerBackend};
use common::jolt_device::{MemoryConfig, MemoryLayout};
use jolt_program::execution::{ExecutionDimensions, JoltProgram, TraceInputs};
use jolt_riscv::{SourceInstruction, SourceInstructionKind as Kind};
use object::{
    File as ObjectFile, Object, ObjectSection, ObjectSymbol, SectionIndex, SectionKind, SymbolKind,
};
use rustc_demangle::demangle;
use serde::Serialize;
use thiserror::Error as ThisError;

const USAGE: &str = "row_census ELF [--profile-mask MASK] [--input FILE | --jeth JEF] \
    [--public-memory INPUT,OUTPUT,STACK,HEAP] [--top N] [--log-t N]";
const DEFAULT_TOP: usize = 40;
const STREAMING_ROWS: usize = 1 << 20;
const UNKNOWN_FUNCTION: &str = "<unknown>";

#[derive(Debug, ThisError)]
enum CensusError {
    #[error("{USAGE}")]
    Usage,
    #[error("log T {0} does not fit a u64 row count")]
    LogT(u32),
    #[error("invalid profile mask {0}")]
    Profile(u16),
    #[error("row counter overflow")]
    Counter,
    #[error("guest halted with ebreak")]
    GuestPanic,
    #[error("traced instruction index {index} at pc {pc:#x} outside decoded image")]
    InstructionIndex { index: u32, pc: u64 },
    #[error("invalid ELF symbol address range")]
    SymbolRange,
}

enum Input {
    Public(PathBuf),
    Jeth(PathBuf),
}

struct Options {
    elf: PathBuf,
    configuration: Configuration,
    input: Option<Input>,
    public_memory: Option<MemoryConfig>,
    top: usize,
    log_t: Option<u32>,
    chunk_rows: Option<u64>,
}

impl Options {
    fn parse(mut args: impl Iterator<Item = OsString>) -> Result<Self, Box<dyn Error>> {
        let elf = args.next().ok_or(CensusError::Usage)?.into();
        let mut configuration = None;
        let mut input = None;
        let mut public_memory = None;
        let mut top = None;
        let mut log_t = None;
        while let Some(flag) = args.next() {
            let value = args.next().ok_or(CensusError::Usage)?;
            match flag.to_str() {
                Some("--profile-mask") if configuration.is_none() => {
                    let mask = value.to_str().ok_or(CensusError::Usage)?.parse()?;
                    configuration =
                        Some(Configuration::from_mask(mask).ok_or(CensusError::Profile(mask))?);
                }
                Some("--input") if input.is_none() => input = Some(Input::Public(value.into())),
                Some("--jeth") if input.is_none() => input = Some(Input::Jeth(value.into())),
                Some("--public-memory") if public_memory.is_none() => {
                    let mut sizes = value.to_str().ok_or(CensusError::Usage)?.split(',');
                    let mut size = || {
                        sizes
                            .next()
                            .ok_or(CensusError::Usage)?
                            .parse::<u64>()
                            .map_err(|_| CensusError::Usage)
                    };
                    public_memory = Some(MemoryConfig {
                        max_input_size: size()?,
                        max_output_size: size()?,
                        max_trusted_advice_size: 0,
                        max_untrusted_advice_size: 0,
                        stack_size: size()?,
                        heap_size: size()?,
                        program_size: None,
                    });
                    if sizes.next().is_some() {
                        return Err(CensusError::Usage.into());
                    }
                }
                Some("--top") if top.is_none() => {
                    top = Some(value.to_str().ok_or(CensusError::Usage)?.parse()?);
                }
                Some("--log-t") if log_t.is_none() => {
                    log_t = Some(value.to_str().ok_or(CensusError::Usage)?.parse()?);
                }
                _ => return Err(CensusError::Usage.into()),
            }
        }
        if public_memory.is_some() && matches!(input, Some(Input::Jeth(_))) {
            return Err(CensusError::Usage.into());
        }
        let chunk_rows = match log_t {
            Some(exponent) => Some(
                1_u64
                    .checked_shl(exponent)
                    .ok_or(CensusError::LogT(exponent))?,
            ),
            None => None,
        };
        Ok(Self {
            elf,
            configuration: configuration.unwrap_or(Configuration::RV64I),
            input,
            public_memory,
            top: top.unwrap_or(DEFAULT_TOP),
            log_t,
            chunk_rows,
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
enum Class {
    Load = 0,
    Store = 1,
    Branch = 2,
    Jump = 3,
    Shift = 4,
    Multiply = 5,
    DivRem = 6,
    Alu = 7,
    Zbc = 8,
    Xgf128 = 9,
    Xkeccak = 10,
    Xbigint = 11,
    Other = 12,
}

impl Class {
    const COUNT: usize = 13;
    const ALL: [Self; Self::COUNT] = [
        Self::Load,
        Self::Store,
        Self::Branch,
        Self::Jump,
        Self::Shift,
        Self::Multiply,
        Self::DivRem,
        Self::Alu,
        Self::Zbc,
        Self::Xgf128,
        Self::Xkeccak,
        Self::Xbigint,
        Self::Other,
    ];

    const fn index(self) -> usize {
        self as usize
    }

    const fn name(self) -> &'static str {
        match self {
            Self::Load => "load",
            Self::Store => "store",
            Self::Branch => "branch",
            Self::Jump => "jump",
            Self::Shift => "shift",
            Self::Multiply => "multiply",
            Self::DivRem => "div_rem",
            Self::Alu => "alu",
            Self::Zbc => "zbc",
            Self::Xgf128 => "xgf128",
            Self::Xkeccak => "xkeccak",
            Self::Xbigint => "xbigint",
            Self::Other => "other",
        }
    }
}

fn classify_instruction(instruction: &SourceInstruction) -> (Cow<'static, str>, Class) {
    let kind = instruction.kind();
    if kind == Kind::Inline {
        if let Some(key) = instruction.row().inline {
            if let Some(call) = KeccakCall::from_key(key) {
                let name = match call {
                    KeccakCall::KeccakF => "KeccakF",
                    KeccakCall::KeccakFXor => "KeccakFXor",
                    KeccakCall::Sha3_256_64 => "Sha3_256_64",
                    KeccakCall::Keccak256_64 => "Keccak256_64",
                };
                return (Cow::Borrowed(name), Class::Xkeccak);
            }
            if let Some(flavour) = bigint_from_key(key) {
                let op = match flavour.operation() {
                    BigintOperation::MulMod => "BigintMulMod",
                    BigintOperation::InvMod => "BigintInvMod",
                };
                return (
                    Cow::Owned(format!("{op}[{}]", flavour.prime_slot())),
                    Class::Xbigint,
                );
            }
            if let Some(binary) = BinaryMultiply::from_key(key) {
                return match binary {
                    BinaryMultiply::Clmul => (Cow::Borrowed("Clmul"), Class::Zbc),
                    BinaryMultiply::Clmulh => (Cow::Borrowed("Clmulh"), Class::Zbc),
                    BinaryMultiply::Clmulr => (Cow::Borrowed("Clmulr"), Class::Zbc),
                    BinaryMultiply::Fmul128 => (Cow::Borrowed("Fmul128"), Class::Xgf128),
                    BinaryMultiply::Fmacc128 => (Cow::Borrowed("Fmacc128"), Class::Xgf128),
                    BinaryMultiply::Fhorner128 => (Cow::Borrowed("Fhorner128"), Class::Xgf128),
                };
            }
        }
        return (Cow::Borrowed(kind.name()), Class::Other);
    }

    let class = match kind {
        Kind::LB | Kind::LBU | Kind::LH | Kind::LHU | Kind::LW | Kind::LWU | Kind::LD => {
            Class::Load
        }
        Kind::SB | Kind::SH | Kind::SW | Kind::SD => Class::Store,
        Kind::BEQ | Kind::BNE | Kind::BLT | Kind::BGE | Kind::BLTU | Kind::BGEU => Class::Branch,
        Kind::JAL | Kind::JALR => Class::Jump,
        Kind::SLL
        | Kind::SLLI
        | Kind::SRL
        | Kind::SRLI
        | Kind::SRA
        | Kind::SRAI
        | Kind::SLLW
        | Kind::SLLIW
        | Kind::SRLW
        | Kind::SRLIW
        | Kind::SRAW
        | Kind::SRAIW => Class::Shift,
        Kind::MUL | Kind::MULH | Kind::MULHSU | Kind::MULHU | Kind::MULW => Class::Multiply,
        Kind::DIV
        | Kind::DIVU
        | Kind::DIVW
        | Kind::DIVUW
        | Kind::REM
        | Kind::REMU
        | Kind::REMW
        | Kind::REMUW => Class::DivRem,
        Kind::ADD
        | Kind::ADDI
        | Kind::ADDW
        | Kind::ADDIW
        | Kind::SUB
        | Kind::SUBW
        | Kind::AND
        | Kind::ANDI
        | Kind::OR
        | Kind::ORI
        | Kind::XOR
        | Kind::XORI
        | Kind::SLT
        | Kind::SLTI
        | Kind::SLTU
        | Kind::SLTIU
        | Kind::LUI
        | Kind::AUIPC => Class::Alu,
        _ => Class::Other,
    };
    (Cow::Borrowed(kind.name()), class)
}

#[derive(Serialize)]
struct CountRow {
    name: String,
    rows: u64,
    share_pct: f64,
}

#[derive(Serialize)]
struct ChunkClassCounts {
    chunk: usize,
    start_row: u64,
    rows: u64,
    by_class: BTreeMap<&'static str, u64>,
}

#[derive(Serialize)]
struct CensusReport {
    profile_mask: u16,
    /// Total executed source rows (one row per executed instruction, including
    /// Keccak and Xbigint port calls, Xgf128 pairs, Zbc multiplies, and Zicclsm
    /// straddling accesses). Matches `segment_scout --producer interpreter`.
    rows: u64,
    /// Source rows grouped by instruction class, descending by row count.
    by_class: Vec<CountRow>,
    /// Source rows grouped by decoded instruction kind (`binary-jolt-isa`),
    /// descending by row count. Each executed instruction counts as one row.
    by_instruction: Vec<CountRow>,
    /// Source rows grouped by the first path segment (crate) of each demangled
    /// ELF symbol, descending by row count.
    by_crate: Vec<CountRow>,
    /// Top `--top` guest functions by executed source rows, demangled from the
    /// ELF symbol table, descending by row count.
    by_function: Vec<CountRow>,
    #[serde(skip_serializing_if = "Option::is_none")]
    log_t: Option<u32>,
    /// Per-chunk class counts over consecutive `2^log_t` source-row windows.
    #[serde(skip_serializing_if = "Option::is_none")]
    chunks: Option<Vec<ChunkClassCounts>>,
}

struct ChunkAccumulator {
    target_rows: u64,
    class_of_inst: Vec<u8>,
    current_start: u64,
    current_rows: u64,
    current_counts: [u64; Class::COUNT],
    completed: Vec<ChunkClassCounts>,
}

impl ChunkAccumulator {
    fn new(target_rows: u64, class_of_inst: Vec<u8>) -> Self {
        Self {
            target_rows,
            class_of_inst,
            current_start: 0,
            current_rows: 0,
            current_counts: [0; Class::COUNT],
            completed: Vec::new(),
        }
    }

    fn flush(&mut self) {
        if self.current_rows == 0 {
            return;
        }
        let mut by_class = BTreeMap::new();
        for class in Class::ALL {
            let count = self.current_counts[class.index()];
            if count != 0 {
                let _ = by_class.insert(class.name(), count);
            }
        }
        let chunk = self.completed.len();
        self.completed.push(ChunkClassCounts {
            chunk,
            start_row: self.current_start,
            rows: self.current_rows,
            by_class,
        });
        self.current_start += self.current_rows;
        self.current_rows = 0;
        self.current_counts = [0; Class::COUNT];
    }

    fn finish(mut self) -> Vec<ChunkClassCounts> {
        self.flush();
        self.completed
    }
}

struct CensusSink {
    rows: u64,
    by_inst: Vec<u64>,
    chunks: Option<ChunkAccumulator>,
}

struct CensusCounts {
    rows: u64,
    by_inst: Vec<u64>,
    chunks: Option<Vec<ChunkClassCounts>>,
}

impl CensusSink {
    fn new(decoded: &[SourceInstruction], chunk_rows: Option<u64>) -> Self {
        let chunks = chunk_rows.map(|target_rows| {
            let class_of_inst = decoded
                .iter()
                .map(|inst| classify_instruction(inst).1 as u8)
                .collect();
            ChunkAccumulator::new(target_rows, class_of_inst)
        });
        Self {
            rows: 0,
            by_inst: vec![0; decoded.len()],
            chunks,
        }
    }
}

impl SourceChunkSink for CensusSink {
    type Output = CensusCounts;
    type Error = CensusError;

    fn push(&mut self, chunk: SourceChunk) -> Result<(), CensusError> {
        self.rows = self
            .rows
            .checked_add(chunk.rows.len() as u64)
            .ok_or(CensusError::Counter)?;
        if let Some(acc) = &mut self.chunks {
            let mut remaining = chunk.rows.as_slice();
            while !remaining.is_empty() {
                let room =
                    usize::try_from(acc.target_rows - acc.current_rows).unwrap_or(usize::MAX);
                let take = remaining.len().min(room);
                let (batch, rest) = remaining.split_at(take);
                for row in batch {
                    let index = row.instruction_index() as usize;
                    let Some(slot) = self.by_inst.get_mut(index) else {
                        return Err(CensusError::InstructionIndex {
                            index: row.instruction_index(),
                            pc: row.pc(),
                        });
                    };
                    *slot += 1;
                    if let Some(&class_id) = acc.class_of_inst.get(index) {
                        if let Some(class_slot) = acc.current_counts.get_mut(usize::from(class_id))
                        {
                            *class_slot += 1;
                        }
                    }
                }
                acc.current_rows += take as u64;
                if acc.current_rows == acc.target_rows {
                    acc.flush();
                }
                remaining = rest;
            }
        } else {
            for row in &chunk.rows {
                let index = row.instruction_index() as usize;
                let Some(slot) = self.by_inst.get_mut(index) else {
                    return Err(CensusError::InstructionIndex {
                        index: row.instruction_index(),
                        pc: row.pc(),
                    });
                };
                *slot += 1;
            }
        }
        Ok(())
    }

    fn finish(self, _: ExecutionDimensions) -> Result<CensusCounts, CensusError> {
        Ok(CensusCounts {
            rows: self.rows,
            by_inst: self.by_inst,
            chunks: self.chunks.map(ChunkAccumulator::finish),
        })
    }
}

struct SizedSymbol {
    name_id: usize,
    start: u64,
    end: u64,
    is_func: bool,
}

struct SectionLabels {
    start: u64,
    end: u64,
    labels: Vec<(u64, usize)>,
}

struct SymbolTable {
    names: Vec<String>,
    boundaries: Vec<(u64, Option<usize>)>,
    sections: Vec<SectionLabels>,
}

impl SymbolTable {
    fn parse(elf: &[u8]) -> Result<Self, Box<dyn Error>> {
        let object = ObjectFile::parse(elf)?;
        let mut text_sections: HashMap<SectionIndex, (u64, u64)> = HashMap::new();
        for section in object.sections() {
            if section.kind() == SectionKind::Text && section.size() != 0 {
                let start = section.address();
                let end = start
                    .checked_add(section.size())
                    .ok_or(CensusError::SymbolRange)?;
                let _ = text_sections.insert(section.index(), (start, end));
            }
        }

        let mut names = Vec::new();
        let mut sized = Vec::new();
        let mut per_section: HashMap<SectionIndex, Vec<(u64, bool, usize)>> = HashMap::new();
        for symbol in object.symbols() {
            if !symbol.is_definition() {
                continue;
            }
            let is_func = match symbol.kind() {
                SymbolKind::Text => true,
                SymbolKind::Unknown | SymbolKind::Label => false,
                _ => continue,
            };
            let Some(section_index) = symbol.section_index() else {
                continue;
            };
            if !text_sections.contains_key(&section_index) {
                continue;
            }
            let raw_name = symbol.name()?;
            if raw_name.is_empty() || raw_name.starts_with(['$', '.']) {
                continue;
            }
            let name = format!("{:#}", demangle(raw_name));
            let name_id = names.len();
            names.push(name);
            let start = symbol.address();
            per_section
                .entry(section_index)
                .or_default()
                .push((start, is_func, name_id));
            if symbol.size() != 0 {
                let end = start
                    .checked_add(symbol.size())
                    .ok_or(CensusError::SymbolRange)?;
                sized.push(SizedSymbol {
                    name_id,
                    start,
                    end,
                    is_func,
                });
            }
        }

        // Exact aliases prefer STT_FUNC over NOTYPE/label, then name order.
        sized.sort_unstable_by(|left, right| {
            (!left.is_func, &names[left.name_id]).cmp(&(!right.is_func, &names[right.name_id]))
        });
        let mut events = Vec::with_capacity(sized.len() * 2);
        for (index, symbol) in sized.iter().enumerate() {
            events.push((symbol.start, true, index));
            events.push((symbol.end, false, index));
        }
        events.sort_unstable();
        let mut active = BTreeSet::new();
        let mut boundaries = Vec::with_capacity(events.len());
        for at_pc in events.chunk_by(|a, b| a.0 == b.0) {
            for &(_, opening, index) in at_pc {
                let symbol = &sized[index];
                let rank = (symbol.start, Reverse(symbol.end), Reverse(index));
                if opening {
                    let _ = active.insert(rank);
                } else {
                    let _ = active.remove(&rank);
                }
            }
            let owner = active
                .last()
                .map(|&(_, _, Reverse(index))| sized[index].name_id);
            boundaries.push((at_pc[0].0, owner));
        }

        let mut sections = Vec::with_capacity(per_section.len());
        for (section_index, mut entries) in per_section {
            let Some(&(start, end)) = text_sections.get(&section_index) else {
                continue;
            };
            entries
                .sort_unstable_by(|a, b| (a.0, !a.1, &names[a.2]).cmp(&(b.0, !b.1, &names[b.2])));
            let mut labels: Vec<(u64, usize)> = Vec::with_capacity(entries.len());
            for (addr, _, name_id) in entries {
                if labels.last().is_none_or(|&(prev, _)| prev != addr) {
                    labels.push((addr, name_id));
                }
            }
            sections.push(SectionLabels { start, end, labels });
        }
        sections.sort_unstable_by_key(|section| section.start);

        Ok(Self {
            names,
            boundaries,
            sections,
        })
    }

    fn resolve(&self, pc: u64) -> &str {
        let index = self.boundaries.partition_point(|&(start, _)| start <= pc);
        if let Some(name_id) = index
            .checked_sub(1)
            .and_then(|previous| self.boundaries.get(previous))
            .and_then(|&(_, id)| id)
        {
            if let Some(name) = self.names.get(name_id) {
                return name;
            }
        }
        for section in &self.sections {
            if section.start <= pc && pc < section.end {
                let pos = section.labels.partition_point(|&(addr, _)| addr <= pc);
                if let Some(&(_, name_id)) = pos
                    .checked_sub(1)
                    .and_then(|previous| section.labels.get(previous))
                {
                    if let Some(name) = self.names.get(name_id) {
                        return name;
                    }
                }
                break;
            }
        }
        UNKNOWN_FUNCTION
    }
}

fn find_matching_angle(rest: &str) -> Option<usize> {
    let mut depth = 1_usize;
    let mut prev = 0_u8;
    for (index, byte) in rest.bytes().enumerate() {
        if byte == b'<' {
            depth += 1;
        } else if byte == b'>' && prev != b'-' {
            depth -= 1;
            if depth == 0 {
                return Some(index);
            }
        }
        prev = byte;
    }
    None
}

fn split_top_level_as(inner: &str) -> (&str, Option<&str>) {
    let mut angle = 0_usize;
    let mut paren = 0_usize;
    let mut bracket = 0_usize;
    let mut prev = 0_u8;
    for (index, byte) in inner.bytes().enumerate() {
        match byte {
            b'<' => angle += 1,
            b'>' if prev != b'-' => angle = angle.saturating_sub(1),
            b'(' => paren += 1,
            b')' => paren = paren.saturating_sub(1),
            b'[' => bracket += 1,
            b']' => bracket = bracket.saturating_sub(1),
            b' ' if angle == 0
                && paren == 0
                && bracket == 0
                && inner.get(index..).is_some_and(|s| s.starts_with(" as ")) =>
            {
                return (inner.get(..index).unwrap_or(inner), inner.get(index + 4..));
            }
            _ => {}
        }
        prev = byte;
    }
    (inner, None)
}

fn strip_type_prefixes(mut ty: &str) -> &str {
    loop {
        ty = ty.trim_start();
        if let Some(rest) = ["&", "mut ", "*const ", "*mut ", "dyn "]
            .into_iter()
            .find_map(|prefix| ty.strip_prefix(prefix))
        {
            ty = rest;
            continue;
        }
        if let Some(rest) = ty.strip_prefix('\'') {
            let ident_len = rest
                .bytes()
                .take_while(|byte| byte.is_ascii_alphanumeric() || *byte == b'_')
                .count();
            if ident_len > 0 {
                if let Some(after) = rest.get(ident_len..).and_then(|s| s.strip_prefix(' ')) {
                    ty = after;
                    continue;
                }
            }
        }
        return ty;
    }
}

fn leading_ident(s: &str) -> Option<&str> {
    let first = *s.as_bytes().first()?;
    if !(first.is_ascii_alphabetic() || first == b'_') {
        return None;
    }
    let len = s
        .bytes()
        .take_while(|byte| byte.is_ascii_alphanumeric() || *byte == b'_')
        .count();
    s.get(..len)
}

fn first_path_segment(ty: &str) -> Option<&str> {
    let stripped = strip_type_prefixes(ty);
    if let Some(inner) = stripped
        .strip_prefix('<')
        .and_then(|rest| rest.get(..find_matching_angle(rest)?))
    {
        let (inner_self, inner_trait) = split_top_level_as(inner);
        return first_path_segment(inner_self).or_else(|| inner_trait.and_then(first_path_segment));
    }
    let ident = leading_ident(stripped)?;
    if stripped
        .get(ident.len()..)
        .is_some_and(|rest| rest.starts_with("::"))
    {
        Some(ident)
    } else {
        None
    }
}

fn crate_name(name: &str) -> &str {
    if name == UNKNOWN_FUNCTION {
        return UNKNOWN_FUNCTION;
    }
    if let Some(inner) = name
        .strip_prefix('<')
        .and_then(|rest| rest.get(..find_matching_angle(rest)?))
    {
        let (self_ty, trait_ty) = split_top_level_as(inner);
        if let Some(segment) = first_path_segment(self_ty) {
            return segment;
        }
        if let Some(segment) = trait_ty.and_then(first_path_segment) {
            return segment;
        }
        let stripped = strip_type_prefixes(self_ty);
        if stripped.starts_with('[') {
            return "<slice>";
        }
        if stripped.starts_with('(') {
            return "<tuple>";
        }
        if let Some(ident) = leading_ident(stripped) {
            return ident;
        }
    }
    if let Some((first, _)) = name.split_once("::") {
        return first;
    }
    name
}

fn share_pct(rows: u64, total: u64) -> f64 {
    if total == 0 {
        0.0
    } else {
        (10_000.0 * rows as f64 / total as f64).round() / 100.0
    }
}

fn into_ranked_rows<S: Into<String>>(
    counts: impl IntoIterator<Item = (S, u64)>,
    total: u64,
    limit: Option<usize>,
) -> Vec<CountRow> {
    let mut rows: Vec<(String, u64)> = counts
        .into_iter()
        .filter(|&(_, count)| count != 0)
        .map(|(name, count)| (name.into(), count))
        .collect();
    rows.sort_unstable_by(|left, right| {
        (Reverse(left.1), &left.0).cmp(&(Reverse(right.1), &right.0))
    });
    if let Some(limit) = limit {
        rows.truncate(limit);
    }
    rows.into_iter()
        .map(|(name, count)| CountRow {
            name,
            rows: count,
            share_pct: share_pct(count, total),
        })
        .collect()
}

fn main() -> Result<(), Box<dyn Error>> {
    let options = Options::parse(env::args_os().skip(1))?;
    let (input, advice, memory, decode) = match options.input {
        Some(Input::Jeth(path)) => (
            Vec::new(),
            postcard::to_stdvec(&fs::read(path)?)?,
            ETHEREUM_BLOCK_MEMORY,
            DecodeMode::DataHoles,
        ),
        Some(Input::Public(path)) => (
            fs::read(path)?,
            Vec::new(),
            options.public_memory.unwrap_or_default(),
            DecodeMode::Strict,
        ),
        None => (
            Vec::new(),
            Vec::new(),
            options.public_memory.unwrap_or_default(),
            DecodeMode::Strict,
        ),
    };
    let elf = fs::read(options.elf)?;
    let program = preprocess_with_configuration(&elf, memory, decode, options.configuration)?;
    let memory = program.memory_config;
    let protected_words = (!advice.is_empty())
        .then(|| program.admit_advice_elf(&elf))
        .transpose()?;
    let inputs = TraceInputs::new(input, advice, Vec::new(), memory);
    let profile = options.configuration.source_profile();
    let (decoded, _, _) = decode_elf_instructions_with_mode(&elf, &profile, decode)?;
    let symbols = SymbolTable::parse(&elf)?;
    let sink = CensusSink::new(&decoded, options.chunk_rows);

    let source = JoltProgram::from_elf_bytes_with_profile(elf, profile.base_isa());
    let streaming_rows = NonZeroUsize::new(STREAMING_ROWS).ok_or(CensusError::Counter)?;
    let mut backend = SourceTracerBackend::for_bytecode(&program.bytecode, decode)
        .with_program_end_limit(MemoryLayout::try_new(&memory)?.stack_end)
        .with_streaming_rows(streaming_rows);
    if let Some(words) = protected_words {
        backend = backend.with_protected_words(words);
    }
    let output = backend.trace_into(&source, inputs, sink)?;
    if output.device.panic {
        return Err(CensusError::GuestPanic.into());
    }
    let counts = output.trace;

    let mut class_totals = [0_u64; Class::COUNT];
    let mut by_instruction: HashMap<Cow<'static, str>, u64> = HashMap::new();
    let mut by_function: HashMap<&str, u64> = HashMap::new();
    for (instruction, &count) in decoded.iter().zip(&counts.by_inst) {
        if count == 0 {
            continue;
        }
        let (name, class) = classify_instruction(instruction);
        class_totals[class.index()] += count;
        *by_instruction.entry(name).or_default() += count;
        let function = symbols.resolve(instruction.row().address as u64);
        *by_function.entry(function).or_default() += count;
    }

    let mut by_crate: HashMap<&str, u64> = HashMap::new();
    for (&function, &count) in &by_function {
        *by_crate.entry(crate_name(function)).or_default() += count;
    }

    let report = CensusReport {
        profile_mask: options.configuration.mask(),
        rows: counts.rows,
        by_class: into_ranked_rows(
            Class::ALL
                .into_iter()
                .map(|class| (class.name(), class_totals[class.index()])),
            counts.rows,
            None,
        ),
        by_instruction: into_ranked_rows(by_instruction, counts.rows, None),
        by_crate: into_ranked_rows(by_crate, counts.rows, None),
        by_function: into_ranked_rows(by_function, counts.rows, Some(options.top)),
        log_t: options.log_t,
        chunks: counts.chunks,
    };

    let mut stdout = io::stdout().lock();
    serde_json::to_writer_pretty(&mut stdout, &report)?;
    writeln!(stdout)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{classify_instruction, crate_name, CensusError, Class, Options};
    use binary_jolt_isa::{
        decode_instruction, BigintFlavour, BinaryJoltExtension, KeccakCall, Profile,
    };
    use std::ffi::OsString;

    // keep: (a) CLI flag validation and checked 2^log_t chunk sizing
    #[test]
    #[expect(clippy::unwrap_used, reason = "valid options must parse")]
    fn options_parse_top_and_checked_log_t() {
        let options = Options::parse(
            [
                "guest.elf",
                "--profile-mask",
                "63",
                "--top",
                "12",
                "--log-t",
                "23",
            ]
            .into_iter()
            .map(OsString::from),
        )
        .unwrap();
        assert_eq!(options.configuration.mask(), 63);
        assert_eq!(options.top, 12);
        assert_eq!(options.chunk_rows, Some(1 << 23));

        let overflow = Options::parse(
            ["guest.elf", "--log-t", "64"]
                .into_iter()
                .map(OsString::from),
        );
        assert!(overflow
            .err()
            .and_then(|err| err.downcast::<CensusError>().ok())
            .is_some_and(|err| matches!(*err, CensusError::LogT(64))));
    }

    // keep: (c) crate-name extraction covers inherent, trait, reference and C symbols
    #[test]
    fn crate_name_handles_rust_and_c_symbols() {
        assert_eq!(
            crate_name("revm_interpreter::instructions::memory::mstore::<Eth>"),
            "revm_interpreter"
        );
        assert_eq!(
            crate_name("<secp256k1_xbigint::curve::Ctx<Precompile>>::chord_end"),
            "secp256k1_xbigint"
        );
        assert_eq!(
            crate_name(
                "<&mut revm_database::states::state::State<Db> as revm_database_interface::Database>::basic"
            ),
            "revm_database"
        );
        assert_eq!(
            crate_name("<[u8] as alloy_rlp::Decodable>::decode"),
            "alloy_rlp"
        );
        assert_eq!(crate_name("memcpy"), "memcpy");
        assert_eq!(crate_name("native_keccak256"), "native_keccak256");
    }

    // keep: (c) repo decoder classification distinguishes every custom family
    #[test]
    #[expect(
        clippy::unwrap_used,
        reason = "fixed legal encodings must decode under the full profile"
    )]
    fn classify_custom_families_from_decoder() {
        let profile = Profile::RV64I
            .with(BinaryJoltExtension::M)
            .with(BinaryJoltExtension::Zbc)
            .with(BinaryJoltExtension::Xgf128)
            .with(BinaryJoltExtension::Xkeccak)
            .with(BinaryJoltExtension::Xbigint);
        let keccak =
            decode_instruction(KeccakCall::KeccakFXor.word(), 0x1000, false, &profile).unwrap();
        assert_eq!(
            classify_instruction(&keccak),
            ("KeccakFXor".into(), Class::Xkeccak)
        );
        let bigint = decode_instruction(
            BigintFlavour::from_slot(4, true).unwrap().word(),
            0x1004,
            false,
            &profile,
        )
        .unwrap();
        assert_eq!(
            classify_instruction(&bigint),
            ("BigintInvMod[4]".into(), Class::Xbigint)
        );
        // clmul x2, x2, x2: funct7=5, funct3=1, opcode=0x33
        let clmul = decode_instruction(
            (5 << 25) | (2 << 20) | (2 << 15) | (1 << 12) | (2 << 7) | 0x33,
            0x1008,
            false,
            &profile,
        )
        .unwrap();
        assert_eq!(classify_instruction(&clmul), ("Clmul".into(), Class::Zbc));
        // fhorner128 x2, x2, x2: funct7=0x60, funct3=2, opcode=0x0b
        let fhorner = decode_instruction(
            (0x60 << 25) | (2 << 20) | (2 << 15) | (2 << 12) | (2 << 7) | 0x0b,
            0x100c,
            false,
            &profile,
        )
        .unwrap();
        assert_eq!(
            classify_instruction(&fhorner),
            ("Fhorner128".into(), Class::Xgf128)
        );
    }
}
