use std::{collections::BTreeMap, fmt::Write};

use binary_jolt_arith::{
    family::capacity::RecordType,
    straddle::{source_kind, Pair},
    AccessKind, KeccakCallExt,
};
use binary_jolt_isa::{BinaryMultiply, KeccakCall, PortCall};
use jolt_riscv::{NormalizedOperands, SourceInstructionKind as Kind};
use tracer::instruction::Instruction;

use super::literal;
use crate::{segment::RecordDomains, transpile::TranspileError};

mod bigint;
mod reachability;

use bigint::write_segment_bigint;
pub(super) use reachability::reachable;

const NO_DOMAIN: u64 = u8::MAX as u64 + 1;

pub(super) struct SegmentCodegen {
    starts: BTreeMap<u64, Option<u8>>,
    straddles: [u8; RecordType::STRADDLE_CLASSES],
}

impl SegmentCodegen {
    pub(super) fn new(domains: &RecordDomains) -> Self {
        Self {
            starts: domains.starts().iter().copied().collect(),
            straddles: domains.straddles(),
        }
    }

    pub(super) fn domain(&self, pc: u64) -> Option<u8> {
        self.starts.get(&pc).copied().flatten()
    }

    // The low half selects the ordinary domain. The high half indexes the
    // crossing table when the effective address spans two words.
    pub(super) fn access_metadata(&self, pc: u64, kind: Kind, rd: u8) -> u64 {
        let access = source_kind(kind, rd).map_or(0, |kind| kind.index() as u64);
        (access << 32) | self.domain(pc).map_or(NO_DOMAIN, u64::from)
    }

    #[expect(clippy::unwrap_used, reason = "writing into a String cannot fail")]
    pub(super) fn preamble(&self, out: &mut String) {
        writeln!(out, "#define JOLT_SEGMENT\n#define NO_DOMAIN {NO_DOMAIN}").unwrap();
        out.push_str("static const uint16_t straddle_domains[][8] = {\n");
        for kind in AccessKind::ALL {
            write!(out, "[{}]={{", kind.index()).unwrap();
            for offset in 0..8 {
                let domain = RecordType::straddle(Pair { kind, offset })
                    .and_then(RecordType::straddle_index)
                    .map_or(NO_DOMAIN, |index| u64::from(self.straddles[index]));
                write!(out, "{domain},").unwrap();
            }
            out.push_str("},\n");
        }
        out.push_str("};\n");
    }

    #[expect(clippy::unwrap_used, reason = "writing into a String cannot fail")]
    pub(super) fn count(&self, out: &mut String, pc: u64) {
        if let Some(domain) = self.domain(pc) {
            writeln!(out, "++segment->counts[{domain}];").unwrap();
        }
    }

    #[expect(clippy::unwrap_used, reason = "writing into a String cannot fail")]
    pub(super) fn binary(
        &self,
        out: &mut String,
        binary: BinaryMultiply,
        pc: u64,
        operands: NormalizedOperands,
    ) -> Result<(), TranspileError> {
        let (Some(rd), Some(rs1), Some(rs2)) = (operands.rd, operands.rs1, operands.rs2) else {
            return Err(TranspileError::TraceLog("native segment binary operands"));
        };
        let register = |r| {
            if r == 0 {
                "UINT64_C(0)".to_owned()
            } else {
                format!("s->x[{r}]")
            }
        };
        match binary {
            BinaryMultiply::Clmul | BinaryMultiply::Clmulh | BinaryMultiply::Clmulr => {
                if rd != 0 {
                    let shift = match binary {
                        BinaryMultiply::Clmul => 0,
                        BinaryMultiply::Clmulh => 64,
                        _ => 63,
                    };
                    writeln!(
                        out,
                        "s->x[{rd}]=(uint64_t)(segment_clmul({},{})>>{shift});",
                        register(rs1),
                        register(rs2),
                    )
                    .unwrap();
                }
                self.count(out, pc);
            }
            BinaryMultiply::Fmul128 | BinaryMultiply::Fmacc128 | BinaryMultiply::Fhorner128 => {
                let (a0, a1, b0, b1) = match binary {
                    BinaryMultiply::Fhorner128 => (rd, rd + 1, rs1, rs1 + 1),
                    _ => (rs1, rs1 + 1, rs2, rs2 + 1),
                };
                writeln!(
                    out,
                    "{{u128 product=segment_gf({},{},{},{});",
                    register(a0),
                    register(a1),
                    register(b0),
                    register(b1),
                )
                .unwrap();
                let xor = match binary {
                    BinaryMultiply::Fmacc128 => Some(rd),
                    BinaryMultiply::Fhorner128 => Some(rs2),
                    _ => None,
                };
                if let Some(r) = xor {
                    writeln!(
                        out,
                        "product^=(u128){}|((u128){}<<64);",
                        register(r),
                        register(r + 1),
                    )
                    .unwrap();
                }
                writeln!(
                    out,
                    "s->x[{rd}]=(uint64_t)product;s->x[{}]=(uint64_t)(product>>64);}}",
                    rd + 1
                )
                .unwrap();
                self.count(out, pc);
            }
        }
        Ok(())
    }
}

#[expect(clippy::unwrap_used, reason = "writing into a String cannot fail")]
pub(super) fn write_segment_ports<'a>(
    out: &mut String,
    instructions: impl Iterator<Item = &'a Instruction>,
) {
    let calls: BTreeMap<_, _> = instructions
        .filter_map(|instruction| {
            PortCall::from_key(instruction.source_instruction().row().inline?)
        })
        .map(|call| (call.advice_code(), call))
        .collect();
    if calls
        .values()
        .any(|call| matches!(call, PortCall::Keccak(_)))
    {
        out.push_str(include_str!("segment/keccak.h"));
    }
    if calls
        .values()
        .any(|call| matches!(call, PortCall::Bigint(_)))
    {
        write_segment_bigint(out);
    }
    out.push_str(
        "static int segment_fast_port(BaseLog *base,const uint64_t *bases,unsigned call,\
         PortInput inputs[3],size_t *writer,uint64_t *post,uint64_t io_buf[25]){\n\
         size_t io_used=0;(void)io_used;(void)io_buf;\n\
         switch(call){\n",
    );
    for (&code, &call) in &calls {
        let ports: Vec<_> = call.ports().collect();
        let writer = ports.iter().position(|port| port.access.writes());
        let Some(writer) = writer else {
            continue;
        };
        writeln!(out, "case {code}: {{").unwrap();
        for (index, port) in ports.iter().enumerate() {
            let base_reg = port.base_register - PortCall::ROW_OPERANDS.0;
            let offset = port.ram_first_word * 8;
            writeln!(
                out,
                "if(bases[{base_reg}]>UINT64_MAX-{offset})return 0;\n\
                 const uint64_t a{index}=bases[{base_reg}]+{offset};"
            )
            .unwrap();
            if port.access.writes() {
                writeln!(
                    out,
                    "const uint64_t *p{index}=segment_port_write_words(base,a{index},{});",
                    port.words
                )
                .unwrap();
            } else {
                writeln!(
                    out,
                    "const uint64_t *p{index}=segment_port_read_words(base,a{index},{},io_buf,&io_used);",
                    port.words
                )
                .unwrap();
            }
            writeln!(
                out,
                "if(!p{index})return 0;\n\
                 inputs[{index}]=(PortInput){{a{index},p{index},{}}};",
                port.words
            )
            .unwrap();
        }
        writeln!(out, "*writer={writer};").unwrap();
        match call {
            PortCall::Keccak(flavour) => {
                let (state, message) = match flavour {
                    KeccakCall::KeccakF => (ports[0].words, 0),
                    KeccakCall::KeccakFXor => (ports[0].words, ports[1].words),
                    KeccakCall::Sha3_256_64 | KeccakCall::Keccak256_64 => {
                        (0, ports[0].words + ports[1].words)
                    }
                };
                let second = if ports.len() > 1 { "p1" } else { "NULL" };
                writeln!(
                    out,
                    "jolt_segment_keccak(post,p0,{second},{state},{message},{},{});",
                    literal(flavour.initialization_constant(8)),
                    literal(flavour.initialization_constant(16)),
                )
                .unwrap();
            }
            PortCall::Bigint(flavour) if flavour.is_inverse() => writeln!(
                out,
                "if(!jolt_segment_invmod(post,p0,{}))return 0;",
                flavour.prime_slot()
            )
            .unwrap(),
            PortCall::Bigint(flavour) => writeln!(
                out,
                "jolt_segment_mulmod(post,p0,p1,{});",
                flavour.prime_slot()
            )
            .unwrap(),
        }
        out.push_str("return 1;\n}\n");
    }
    out.push_str("default:return 0;\n}\n}\n");
    out.push_str(include_str!("segment/port.c"));
}
