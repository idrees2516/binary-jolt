//! Canonical halt encodings for terminal bytecode successors.

use binary_jolt_arith::bytecode::variant_code;
use binary_jolt_arith::lanes::LaneLayout;
use binary_jolt_arith::{
    BitsRow, Bytecode, BytecodeRow, Configuration, Grid, Variant, SHEET_COLUMNS,
};
use jolt_field::{Zero, F128};

use crate::domain::StageDomain;
use crate::points::{equality_table, PointsError};
use crate::statement::check_final_pc;
use std::iter::repeat;

// The coefficient bits are disjoint so equality to one at a Boolean index
// enforces each part of the predicate without a separate random challenge.
const IMMEDIATE_SHIFT: u32 = 1;
const OPERANDS_SHIFT: u32 = IMMEDIATE_SHIFT + u32::BITS;
pub(crate) const HALT_COEFFICIENT_MAX: u64 = (OPERANDS_SHIFT + 62) as u64;

/// The static lane combination with value one at the halt the public panic bit
/// claims: `SUCCESS` when it is 0 and `EBREAK` when it is 1, with a zero low
/// immediate word and equal source register names. Both halts leave registers
/// and RAM unchanged. Typed lowering gives both zero operands, so the predicate
/// reads no `rd`; every former halt encoding (`jal x0, 0`, the zero-offset
/// branches and `ecall`) falls outside it.
pub struct HaltSuccessor;

impl HaltSuccessor {
    /// The halt variant that `panic` claims.
    pub const fn variant(panic: bool) -> Variant {
        if panic {
            Variant::EBREAK
        } else {
            Variant::SUCCESS
        }
    }

    /// Numerical recipe for a row producer using catalogue variant codes.
    pub const fn recipe(panic: bool) -> [u64; 3] {
        [
            1 << variant_code(Some(Self::variant(panic))),
            IMMEDIATE_SHIFT as u64,
            OPERANDS_SHIFT as u64,
        ]
    }

    /// Polynomial coefficients for the address membership table on this row.
    pub fn row_value(row: &BytecodeRow, panic: bool) -> u64 {
        let [variants, imm_shift, regs_shift] = Self::recipe(panic);
        if row.variant.is_none() {
            return 0;
        }
        ((variants >> variant_code(row.variant)) & 1)
            | (u64::from(row.imm as u32) << imm_shift)
            | (u64::from(row.rs1 ^ row.rs2) << regs_shift)
    }

    /// Whether the valid row at `pc` is the halt that `panic` claims.
    pub fn ends_at(bytecode: &Bytecode, pc: u64, panic: bool) -> bool {
        bytecode
            .index_of_pc(pc)
            .and_then(|index| bytecode.rows().get(index))
            .is_some_and(|row| Self::row_value(row, panic) == 1)
    }

    pub(crate) fn coefficient(code: u8) -> u64 {
        let code = u32::from(code);
        if code < OPERANDS_SHIFT {
            1 << code
        } else {
            u64::from(code - OPERANDS_SHIFT + 1) << OPERANDS_SHIFT
        }
    }

    /// The column weights of `H`: `H(k) = Σ_c weights[c]·b_c(k)` over the bits
    /// `b_c(k)` of row `k`, which a committed program's static read uses.
    pub(crate) fn weights(configuration: Configuration, panic: bool) -> Vec<F128> {
        let mut weights = vec![F128::zero(); SHEET_COLUMNS];
        for (lane, code) in Self::columns(configuration, panic) {
            if let Some(weight) = weights.get_mut(lane) {
                *weight += F128::from_raw(u128::from(Self::coefficient(code)));
            }
        }
        weights
    }

    pub(crate) fn columns(
        configuration: Configuration,
        panic: bool,
    ) -> impl Iterator<Item = (usize, u8)> {
        let layout = LaneLayout::new(configuration);
        let start = layout.variant.start;
        let variant = configuration
            .selector(Self::variant(panic))
            .map(move |offset| (start + offset, 0));
        let immediate = layout.imm_low.zip(1..);
        // Register selectors are one-hot by name, so each name contributes
        // all of its set bits to the XOR of the source register names.
        let register_column = |(lane, name): (usize, u8)| (lane, OPERANDS_SHIFT as u8 + name - 1);
        variant
            .into_iter()
            .chain(immediate)
            .chain(layout.rs1.zip(1..32).map(register_column))
            .chain(
                layout
                    .rs2
                    .zip(configuration.register_names().skip(1))
                    .map(register_column),
            )
    }

    pub(crate) fn matches_encoded(
        configuration: Configuration,
        panic: bool,
        row: &BitsRow,
    ) -> bool {
        Self::packed(configuration, panic, row) == 1
    }

    /// The halt combination of `row`, one exactly at the halt `panic` claims.
    fn packed(configuration: Configuration, panic: bool, row: &BitsRow) -> u64 {
        Self::columns(configuration, panic).fold(0_u64, |value, (lane, coefficient)| {
            let set = row
                .get(lane / 64)
                .is_some_and(|word| word & (1 << (lane % 64)) != 0);
            if set {
                value ^ Self::coefficient(coefficient)
            } else {
                value
            }
        })
    }
}

/// The tables of the endpoint lookup over the `2^n` bytecode indices: `V(k)`
/// is one where the PC of slot `k` passes [`check_final_pc`] at `k`, `W(k)`
/// packs that PC and `H(k)` packs the halt combination of row `k`. A table
/// built without rows, as for a committed program, has no `H`.
pub struct HaltTables {
    entries: Vec<[F128; 2]>,
    halt: Option<Vec<F128>>,
}

impl HaltTables {
    pub fn new(
        grid: &Grid,
        log_K_bytecode: usize,
        (configuration, panic): (Configuration, bool),
        rows: Option<&[BitsRow]>,
    ) -> Result<Self, PointsError> {
        let maximum = configuration.max_log_bytecode();
        if log_K_bytecode > maximum {
            return Err(PointsError::Dimension {
                expected: maximum,
                actual: log_K_bytecode,
            });
        }
        let allocation = |_| PointsError::Allocation {
            variables: log_K_bytecode,
        };
        let mut entries = Vec::new();
        (entries.try_reserve_exact(1 << log_K_bytecode)).map_err(allocation)?;
        let word = |value: u64| F128::from_raw(u128::from(value));
        for index in 0..1_usize << log_K_bytecode {
            let slot = (grid.pc_at(index as u64)).filter(|&pc| {
                check_final_pc(grid, log_K_bytecode, pc).is_ok_and(|valid| valid == index)
            });
            entries.push([u64::from(slot.is_some()), slot.unwrap_or(0)].map(word));
        }
        let packed = |row| HaltSuccessor::packed(configuration, panic, row);
        let halt = rows.map(|rows| {
            let mut halt = Vec::new();
            (halt.try_reserve_exact(entries.len())).map_err(allocation)?;
            halt.extend((0..entries.len()).map(|index| word(rows.get(index).map_or(0, packed))));
            Ok::<_, PointsError>(halt)
        });
        Ok(Self {
            entries,
            halt: halt.transpose()?,
        })
    }

    /// `λV(k) + μW(k) + νH(k)` at every index, with `H` zero when absent.
    pub fn weighted(&self, [lambda, mu, nu]: [F128; 3]) -> Vec<F128> {
        let halt = (self.halt.iter().flatten().copied()).chain(repeat(F128::zero()));
        (self.entries.iter().zip(halt))
            .map(|(&[v, w], h)| lambda * v + mu * w + nu * h)
            .collect()
    }

    /// `[V(r), W(r)]` and `H(r)` at a point `r` of `n` coordinates, low
    /// variable first; `H(r)` is absent without rows.
    pub fn at(&self, r: &[F128]) -> Result<([F128; 2], Option<F128>), PointsError> {
        let variables = self.entries.len().trailing_zeros() as usize;
        if r.len() != variables {
            return Err(PointsError::Dimension {
                expected: variables,
                actual: r.len(),
            });
        }
        let eq = equality_table(r)?;
        let [v, w] = (eq.iter().zip(&self.entries))
            .fold([F128::zero(); 2], |[v, w], (&e, &[a, b])| {
                [v + e * a, w + e * b]
            });
        let dot = |halt: &[F128]| (eq.iter().zip(halt)).fold(F128::zero(), |s, (&e, &h)| s + e * h);
        Ok(([v, w], self.halt.as_deref().map(dot)))
    }
}

/// `λ + μ pack(f) + ν`, with bit `l` of `f` at binary field basis position `l`.
pub fn endpoint_target<D: StageDomain>(
    domain: &D,
    f: &[D::Value; 64],
    [lambda, mu, nu]: [F128; 3],
) -> D::Value {
    (f.iter().zip(0..u128::BITS)).fold(domain.constant(lambda + nu), |sum, (bit, l)| {
        domain.add_scaled(&sum, bit, mu * F128::from_raw(1 << l))
    })
}

#[cfg(test)]
#[expect(
    clippy::unwrap_used,
    clippy::indexing_slicing,
    reason = "test fixtures fail by assertion"
)]
mod tests {
    use super::*;
    use crate::claims::bytecode_read::{BytecodeReadAddressSymbolic, FinalRow};
    use binary_jolt_arith::{Codec, Layout, INSTRUCTION_BYTES};
    use binary_jolt_isa::decode_instruction;
    use jolt_field::{CanonicalEncoding, One, Zero, F128};
    use jolt_protocol_traits::expr::SymbolicSumcheck;
    use jolt_riscv::JOLT_SUCCESS_WORD;

    // keep: (e) non-halt instructions and wrong halt kinds fail the predicate
    #[test]
    fn halt_predicate_owners_accept_only_the_claimed_halt() {
        const EBREAK_WORD: u32 = 0x0010_0073;
        let words = [
            JOLT_SUCCESS_WORD,
            EBREAK_WORD,
            0x0000_006f, // jal x0, 0
            0x0010_8063, // beq x1, x1, 0
            0x0010_d063, // bge x1, x1, 0
            0x0000_7063, // bgeu x0, x0, 0
            0x0000_0073, // ecall
            0x0000_0013, // addi x0, x0, 0
        ];
        for configuration in Configuration::ALL {
            let (bytecode, encoded, log_K) = fixture(configuration, 11, &words);
            for panic in [false, true] {
                let mut relation = BytecodeReadAddressSymbolic::new((log_K, configuration));
                relation.final_row = FinalRow::Halt(panic);
                for (index, row) in bytecode.rows().iter().enumerate() {
                    let expected = index == usize::from(panic);
                    let bit = |lane: usize| {
                        if encoded[index][lane / 64] >> (lane % 64) & 1 == 1 {
                            F128::one()
                        } else {
                            F128::zero()
                        }
                    };
                    let committed = relation
                        .output_value(
                            (F128::zero(), F128::one(), F128::one()),
                            F128::zero(),
                            |lane| Ok::<_, ()>(bit(lane)),
                            |code| {
                                F128::from_bytes_le_reduced(
                                    &HaltSuccessor::coefficient(code).to_le_bytes(),
                                )
                            },
                        )
                        .unwrap();
                    assert_eq!(
                        committed == F128::one(),
                        expected,
                        "{configuration} {index}"
                    );
                    assert_eq!(
                        HaltSuccessor::matches_encoded(configuration, panic, &encoded[index]),
                        expected
                    );
                    assert_eq!(HaltSuccessor::row_value(row, panic) == 1, expected);
                    assert_eq!(
                        HaltSuccessor::ends_at(
                            &bytecode,
                            bytecode.grid().text_pc(index as u64).unwrap(),
                            panic
                        ),
                        expected
                    );
                }
            }
        }
    }

    fn fixture(
        configuration: Configuration,
        log_T: usize,
        words: &[u32],
    ) -> (Bytecode, Vec<BitsRow>, usize) {
        let layout = Layout::new_with_configuration(log_T, 5, 0, configuration).unwrap();
        let profile = configuration.source_profile();
        let source = (words.iter().zip(0..))
            .map(|(&word, i)| decode_instruction(word, i * INSTRUCTION_BYTES, false, &profile))
            .collect::<Result<Vec<_>, _>>()
            .unwrap();
        let bytecode = Bytecode::preprocess(&source, &layout).unwrap();
        let codec = Codec::for_configuration(configuration, 0, bytecode.pc_base());
        let rows = (bytecode.rows().iter())
            .map(|row| codec.encode(row).unwrap())
            .collect();
        (bytecode, rows, layout.log_K_bytecode())
    }

    const WORDS: [u32; 3] = [JOLT_SUCCESS_WORD, 0x0010_0073, 0x0000_006f];

    fn bits(value: u64, width: usize) -> Vec<F128> {
        (0..width)
            .map(|l| F128::from_raw(u128::from(value >> l & 1)))
            .collect()
    }

    // keep: (c) on a grid with an odd tail `V` and `W` are one and the text PC exactly off
    // the tail, and the bracket at an index meets the target of `f` exactly where
    // `check_final_pc` maps `f` to that index and the row is the claimed halt
    #[test]
    fn halt_tables_accept_the_final_pc_only_at_a_halting_text_slot() {
        use jolt_transcript::ClearDomain;
        let configuration = Configuration::ALL.into_iter().find(|c| c.ap()).unwrap();
        let (bytecode, rows, n) = fixture(configuration, 4, &WORDS);
        let grid = bytecode.grid();
        assert!(grid.in_odd_tail((1 << n) - 1));
        assert_eq!(rows.len(), 1 << n);
        let c = [3, 5, 7].map(F128::from_raw);
        for panic in [false, true] {
            let tables = HaltTables::new(grid, n, (configuration, panic), Some(&rows)).unwrap();
            let mut accepted = 0;
            for (k, row) in rows.iter().enumerate() {
                let ([v, w], halt) = tables.at(&bits(k as u64, n)).unwrap();
                let text = (!grid.in_odd_tail(k as u64)).then(|| grid.text_pc(k as u64).unwrap());
                let expected = [u64::from(text.is_some()), text.unwrap_or(0)];
                assert_eq!([v, w], expected.map(|x| F128::from_raw(x.into())), "{k}");
                let bracket = c[0] * v + c[1] * w + c[2] * halt.unwrap();
                let halts = HaltSuccessor::matches_encoded(configuration, panic, row);
                for f in [
                    grid.pc_at(k as u64).unwrap(),
                    grid.text_pc(k as u64).unwrap() + 4,
                ] {
                    let valid = check_final_pc(grid, n, f).is_ok_and(|index| index == k);
                    let f = bits(f, 64).try_into().unwrap();
                    let accepts = bracket == endpoint_target(&ClearDomain, &f, c);
                    assert_eq!(accepts, valid && halts, "{panic} {k}");
                    accepted += usize::from(accepts);
                }
            }
            assert_eq!(accepted, 1);
        }
    }

    // keep: (c) off the hypercube the tables evaluate to the extension of the prover's
    // weighted table; a table without rows has no `H`, and bad dimensions fail
    #[test]
    fn halt_tables_evaluate_the_weighted_table_at_a_non_boolean_point() {
        let configuration = Configuration::RV64I;
        let (bytecode, rows, n) = fixture(configuration, 4, &WORDS);
        let (grid, claim) = (bytecode.grid(), (configuration, false));
        let c = [3, 5, 7].map(F128::from_raw);
        let r: Vec<_> = (9..).take(n).map(F128::from_raw).collect();
        let tables = HaltTables::new(grid, n, claim, Some(&rows)).unwrap();
        let ([v, w], halt) = tables.at(&r).unwrap();
        let weighted = equality_table(&r)
            .unwrap()
            .into_iter()
            .zip(tables.weighted(c));
        let expected = weighted.fold(F128::zero(), |sum, (e, b)| sum + e * b);
        assert_eq!(c[0] * v + c[1] * w + c[2] * halt.unwrap(), expected);
        let committed = HaltTables::new(grid, n, claim, None).unwrap();
        assert_eq!(committed.at(&r).unwrap(), ([v, w], None));
        assert!(committed.at(&r[1..]).is_err());
        let wide = configuration.max_log_bytecode() + 1;
        assert!(HaltTables::new(grid, wide, claim, None).is_err());
    }
}
