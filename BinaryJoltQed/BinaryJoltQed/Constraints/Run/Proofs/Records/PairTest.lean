import BinaryJoltQed.Constraints.Run.Proofs.Records.Gf128
import BinaryJoltQed.Constraints.Run.Proofs.Records.Carryless
import BinaryJoltQed.InstructionSet.Full.Union

/-!
# The packed `Pair` test over the full instruction set

The packed bytecode sheet sets the `Pair` lane of a row that selects `ADVICE` and whose immediate
is an Xgf128 advice code (`Protocol.Configured.pairCodes`). This file proves that the test picks
out exactly the Xgf128 rows among the lowered rows of `fullSet cfg`.

The five members lower as follows.
* An Xgf128 row selects `ADVICE` with an advice code 263, 271 or 279.
* An RV64IM row selects `ADVICE` only for an M instruction. Its immediate is then 0 to 12.
* A Zbc row stores 13, 14 or 15, or 0 on its `NOOP` row.
* An Xkeccak row stores 512 to 515, and an Xbigint row 768 to 777.

## Main statements

* `fullSet_lower_pairTest_iff`: a lowered row of `fullSet cfg` passes the `Pair` test exactly
  when its instruction is an Xgf128 instruction.
-/

namespace BinaryJoltQed.Constraints.Run

open BinaryJoltQed.Rv64i (Word Reg)
open BinaryJoltQed.Bytecode (Configuration BytecodeRow Variant)
open BinaryJoltQed.Full

/-! ## RV64IM rows -/

/-- A routed source row selects `ADVICE` only when it was built as an `ADVICE` row. A destination
`x0` turns `ADVICE` into `NOOP`. -/
private theorem sourceRow_variant_advice {pc imm : Word} {v : Variant} {rs1 rs2 rd : Reg}
    (h : (Rv64i.sourceRow pc imm v rs1 rs2 rd).variant = some .ADVICE) : v = .ADVICE := by
  simp only [Rv64i.sourceRow, Option.some.injEq] at h
  split at h
  · cases v <;> first | rfl | (simp [Rv64i.withRdX0] at h)
  · exact h

/-- No M code is a `Pair` immediate: the codes are 0 to 7. -/
private theorem mulDivOp_code_not_mem (op : Rv64i.MulDivOp) :
    op.code ∉ Protocol.Configured.pairCodes := by
  cases op <;> decide

/-- No word-form M code is a `Pair` immediate: the codes are 8 to 12. -/
private theorem mulDivWOp_code_not_mem (op : Rv64i.MulDivWOp) :
    op.code ∉ Protocol.Configured.pairCodes := by
  cases op <;> decide

/-- **No RV64IM row passes the packed `Pair` test.** Only an M instruction gives an `ADVICE` row,
and its immediate is its M code or zero. -/
private theorem rowOf_not_pairTest (lowestAddress pc : Word) (j : Rv64i.Instr) :
    ¬ ((Rv64i.rowOf lowestAddress pc j).variant = some .ADVICE ∧
      (Rv64i.rowOf lowestAddress pc j).imm ∈ Protocol.Configured.pairCodes) := by
  rintro ⟨hv, hm⟩
  cases j
  case mulDiv op rd _ _ =>
    have code : (if rd = 0 then (0 : Word) else op.code) ∈ Protocol.Configured.pairCodes := hm
    split at code
    · exact absurd code (by decide)
    · exact mulDivOp_code_not_mem op code
  case mulDivW op rd _ _ =>
    have code : (if rd = 0 then (0 : Word) else op.code) ∈ Protocol.Configured.pairCodes := hm
    split at code
    · exact absurd code (by decide)
    · exact mulDivWOp_code_not_mem op code
  all_goals first
    | exact absurd (sourceRow_variant_advice hv) (by decide)
    | (rename_i op _ _ _
       cases op <;> exact absurd (sourceRow_variant_advice hv) (by decide))

/-- The row that `Rv64i.Configured.lower` returns has the variant and immediate of `rowOf`. The
lowering only adds the mode of an M instruction. -/
private theorem configured_lower_fields {cfg : Configuration} {lowestAddress pc : Word}
    {j : Rv64i.Instr} {row : BytecodeRow}
    (h : Rv64i.Configured.lower cfg lowestAddress pc j = some row) :
    row.variant = (Rv64i.rowOf lowestAddress pc j).variant ∧
      row.imm = (Rv64i.rowOf lowestAddress pc j).imm := by
  unfold Rv64i.Configured.lower at h
  split at h
  · cases h
  · obtain rfl := Option.some.inj h
    cases j <;> exact ⟨rfl, rfl⟩

/-! ## The union -/

/-- **A lowered row of the full instruction set passes the packed `Pair` test exactly when it is
an Xgf128 row.** The test asks that the row select `ADVICE` and that its immediate be one of
`Protocol.Configured.pairCodes`.

Read `i` as a pair of a present member `i.1.1` and an instruction of that member. The premise
`lowered` says the configuration lowers `i` to `row`. Every member has a lowering, so the
statement covers the whole union. With `xgf128` and a valid row, the test is `Full.pairAt`.
Rust's `pair` test reads the row's mode `Mode::Gf` instead.
`crates/binary-jolt-arith/src/codec.rs::Codec::encode` -/
theorem fullSet_lower_pairTest_iff {cfg : Configuration} {lowestAddress pc : Word}
    {i : (fullSet cfg).Instr} {row : BytecodeRow}
    (lowered : (fullSet cfg).lower cfg lowestAddress pc i = some row) :
    (row.variant = some .ADVICE ∧ row.imm ∈ Protocol.Configured.pairCodes) ↔
      i.1.1 = .gf128 := by
  obtain ⟨⟨m, present⟩, j⟩ := i
  cases m with
  | base =>
    change Rv64i.Configured.lower cfg lowestAddress pc j = some row at lowered
    obtain ⟨hv, hi⟩ := configured_lower_fields lowered
    refine iff_of_false (fun h => rowOf_not_pairTest lowestAddress pc j ⟨?_, ?_⟩) (by simp)
    · exact hv.symm.trans h.1
    · exact hi ▸ h.2
  | zbc =>
    change (if cfg.zbc then some (j.row pc) else none) = some row at lowered
    split at lowered
    · obtain rfl := Option.some.inj lowered
      exact iff_of_false (fun h => Zbc.Instr.row_imm_not_mem_pairCodes pc j h.2) (by simp)
    · cases lowered
  | gf128 =>
    change Gf128Set.lower cfg pc j = some row at lowered
    unfold Gf128Set.lower at lowered
    split at lowered
    · obtain rfl := Option.some.inj lowered
      exact iff_of_true (Gf128Set.row_pairTest pc j) rfl
    · cases lowered
  | keccak =>
    change Keccak.lower cfg pc j = some row at lowered
    unfold Keccak.lower at lowered
    split at lowered
    · obtain rfl := Option.some.inj lowered
      refine iff_of_false (fun h => ?_) (by simp)
      have code : Keccak.adviceCode j ∈ Protocol.Configured.pairCodes := h.2
      revert code
      cases j <;> decide
    · cases lowered
  | bigint =>
    change Bigint.lower cfg lowestAddress pc j = some row at lowered
    unfold Bigint.lower at lowered
    split at lowered
    · obtain rfl := Option.some.inj lowered
      refine iff_of_false (fun h => ?_) (by simp)
      have code : BitVec.ofNat 64 (Bigint.adviceCode j) ∈ Protocol.Configured.pairCodes := h.2
      revert code
      rcases j with m | m <;> cases m <;> decide
    · cases lowered

end BinaryJoltQed.Constraints.Run
