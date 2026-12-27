import BinaryJoltQed.InstructionSet.Sets.Rv64im
import BinaryJoltQed.InstructionSet.Laws
import BinaryJoltQed.Machine.Run.Proofs.Retirement

/-!
# The laws of the base instruction set

`rv64im_lawful` proves the five laws of `InstructionSet.Lawful` for `rv64im`.

* A word encodes at most one base instruction (`sourceDecodes_unique`).
* Lowering accepts exactly the enabled instructions and never sets `Exit`.
* Sail retires an ordinary base instruction when the machine executes it, and the two next
  states agree (`retires_of_exec`).

The two step laws differ in their PC hypotheses. `Lawful.sound` assumes no alignment.
`Lawful.complete` assumes that both PCs are multiples of four. Sail enables compressed
instructions, so it fetches a full word at any even PC. A successful fetch gives an even PC
(`pc_even_of_fetchesWord`). `retires_of_exec` needs only that fact, so it serves both laws. It
runs Sail's step from the fetched word (`FetchesWord`), not from a program and its code image as
`Machine.Run.retire_with_code` does.
-/

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions
open BinaryJoltQed.Rv64i
open BinaryJoltQed.Bytecode (Configuration)

noncomputable section

namespace BinaryJoltQed.Full

namespace Rv64im

variable {K : ℕ}

/-- Jolt's decoded form of a base instruction, read back. `ofRiscv (toRiscv i) = i` for every
`i` other than `jolt.success`, so `toRiscv` is injective. -/
private def ofRiscv : RiscvInstruction → Option Instr
  | .LUI (.Regidx rd) imm => some (.lui rd imm)
  | .AUIPC (.Regidx rd) imm => some (.auipc rd imm)
  | .JAL (.Regidx rd) imm => some (.jal rd imm)
  | .JALR (.Regidx rd) (.Regidx rs1) imm => some (.jalr rd rs1 imm)
  | .ADDIW (.Regidx rd) (.Regidx rs1) imm => some (.addiw rd rs1 imm)
  | .BEQ (.Regidx rs1) (.Regidx rs2) imm => some (.branch .beq rs1 rs2 imm)
  | .BNE (.Regidx rs1) (.Regidx rs2) imm => some (.branch .bne rs1 rs2 imm)
  | .BLT (.Regidx rs1) (.Regidx rs2) imm => some (.branch .blt rs1 rs2 imm)
  | .BGE (.Regidx rs1) (.Regidx rs2) imm => some (.branch .bge rs1 rs2 imm)
  | .BLTU (.Regidx rs1) (.Regidx rs2) imm => some (.branch .bltu rs1 rs2 imm)
  | .BGEU (.Regidx rs1) (.Regidx rs2) imm => some (.branch .bgeu rs1 rs2 imm)
  | .LB (.Regidx rd) (.Regidx rs1) imm => some (.load .lb rd rs1 imm)
  | .LH (.Regidx rd) (.Regidx rs1) imm => some (.load .lh rd rs1 imm)
  | .LW (.Regidx rd) (.Regidx rs1) imm => some (.load .lw rd rs1 imm)
  | .LD (.Regidx rd) (.Regidx rs1) imm => some (.load .ld rd rs1 imm)
  | .LBU (.Regidx rd) (.Regidx rs1) imm => some (.load .lbu rd rs1 imm)
  | .LHU (.Regidx rd) (.Regidx rs1) imm => some (.load .lhu rd rs1 imm)
  | .LWU (.Regidx rd) (.Regidx rs1) imm => some (.load .lwu rd rs1 imm)
  | .SB (.Regidx rs2) (.Regidx rs1) imm => some (.store .sb rs2 rs1 imm)
  | .SH (.Regidx rs2) (.Regidx rs1) imm => some (.store .sh rs2 rs1 imm)
  | .SW (.Regidx rs2) (.Regidx rs1) imm => some (.store .sw rs2 rs1 imm)
  | .SD (.Regidx rs2) (.Regidx rs1) imm => some (.store .sd rs2 rs1 imm)
  | .ADDI (.Regidx rd) (.Regidx rs1) imm => some (.opImm .addi rd rs1 imm)
  | .SLTI (.Regidx rd) (.Regidx rs1) imm => some (.opImm .slti rd rs1 imm)
  | .SLTIU (.Regidx rd) (.Regidx rs1) imm => some (.opImm .sltiu rd rs1 imm)
  | .XORI (.Regidx rd) (.Regidx rs1) imm => some (.opImm .xori rd rs1 imm)
  | .ORI (.Regidx rd) (.Regidx rs1) imm => some (.opImm .ori rd rs1 imm)
  | .ANDI (.Regidx rd) (.Regidx rs1) imm => some (.opImm .andi rd rs1 imm)
  | .SLLI (.Regidx rd) (.Regidx rs1) shamt => some (.shiftImm .slli rd rs1 shamt)
  | .SRLI (.Regidx rd) (.Regidx rs1) shamt => some (.shiftImm .srli rd rs1 shamt)
  | .SRAI (.Regidx rd) (.Regidx rs1) shamt => some (.shiftImm .srai rd rs1 shamt)
  | .SLLIW (.Regidx rd) (.Regidx rs1) shamt => some (.shiftImmW .slliw rd rs1 shamt)
  | .SRLIW (.Regidx rd) (.Regidx rs1) shamt => some (.shiftImmW .srliw rd rs1 shamt)
  | .SRAIW (.Regidx rd) (.Regidx rs1) shamt => some (.shiftImmW .sraiw rd rs1 shamt)
  | .ADD (.Regidx rd) (.Regidx rs1) (.Regidx rs2) => some (.op .add rd rs1 rs2)
  | .SUB (.Regidx rd) (.Regidx rs1) (.Regidx rs2) => some (.op .sub rd rs1 rs2)
  | .SLL (.Regidx rd) (.Regidx rs1) (.Regidx rs2) => some (.op .sll rd rs1 rs2)
  | .SLT (.Regidx rd) (.Regidx rs1) (.Regidx rs2) => some (.op .slt rd rs1 rs2)
  | .SLTU (.Regidx rd) (.Regidx rs1) (.Regidx rs2) => some (.op .sltu rd rs1 rs2)
  | .XOR (.Regidx rd) (.Regidx rs1) (.Regidx rs2) => some (.op .xor rd rs1 rs2)
  | .SRL (.Regidx rd) (.Regidx rs1) (.Regidx rs2) => some (.op .srl rd rs1 rs2)
  | .SRA (.Regidx rd) (.Regidx rs1) (.Regidx rs2) => some (.op .sra rd rs1 rs2)
  | .OR (.Regidx rd) (.Regidx rs1) (.Regidx rs2) => some (.op .or rd rs1 rs2)
  | .AND (.Regidx rd) (.Regidx rs1) (.Regidx rs2) => some (.op .and rd rs1 rs2)
  | .ADDW (.Regidx rd) (.Regidx rs1) (.Regidx rs2) => some (.opW .addw rd rs1 rs2)
  | .SUBW (.Regidx rd) (.Regidx rs1) (.Regidx rs2) => some (.opW .subw rd rs1 rs2)
  | .SLLW (.Regidx rd) (.Regidx rs1) (.Regidx rs2) => some (.opW .sllw rd rs1 rs2)
  | .SRLW (.Regidx rd) (.Regidx rs1) (.Regidx rs2) => some (.opW .srlw rd rs1 rs2)
  | .SRAW (.Regidx rd) (.Regidx rs1) (.Regidx rs2) => some (.opW .sraw rd rs1 rs2)
  | .MUL (.Regidx rd) (.Regidx rs1) (.Regidx rs2) => some (.mulDiv .mul rd rs1 rs2)
  | .MULH (.Regidx rd) (.Regidx rs1) (.Regidx rs2) => some (.mulDiv .mulh rd rs1 rs2)
  | .MULHSU (.Regidx rd) (.Regidx rs1) (.Regidx rs2) => some (.mulDiv .mulhsu rd rs1 rs2)
  | .MULHU (.Regidx rd) (.Regidx rs1) (.Regidx rs2) => some (.mulDiv .mulhu rd rs1 rs2)
  | .DIV (.Regidx rd) (.Regidx rs1) (.Regidx rs2) _ => some (.mulDiv .div rd rs1 rs2)
  | .DIVU (.Regidx rd) (.Regidx rs1) (.Regidx rs2) _ => some (.mulDiv .divu rd rs1 rs2)
  | .REM (.Regidx rd) (.Regidx rs1) (.Regidx rs2) _ => some (.mulDiv .rem rd rs1 rs2)
  | .REMU (.Regidx rd) (.Regidx rs1) (.Regidx rs2) _ => some (.mulDiv .remu rd rs1 rs2)
  | .MULW (.Regidx rd) (.Regidx rs1) (.Regidx rs2) => some (.mulDivW .mulw rd rs1 rs2)
  | .DIVW (.Regidx rd) (.Regidx rs1) (.Regidx rs2) _ => some (.mulDivW .divw rd rs1 rs2)
  | .DIVUW (.Regidx rd) (.Regidx rs1) (.Regidx rs2) _ => some (.mulDivW .divuw rd rs1 rs2)
  | .REMW (.Regidx rd) (.Regidx rs1) (.Regidx rs2) _ => some (.mulDivW .remw rd rs1 rs2)
  | .REMUW (.Regidx rd) (.Regidx rs1) (.Regidx rs2) _ => some (.mulDivW .remuw rd rs1 rs2)
  | .FENCE => some .fence
  | .ECALL => some .ecall
  | .EBREAK => some .ebreak
  | _ => none

/-- `ofRiscv` reads back every decoded form that `toRiscv` produces. -/
private theorem ofRiscv_toRiscv {i : Instr} {riscv : RiscvInstruction}
    (h : toRiscv i = some riscv) : ofRiscv riscv = some i := by
  cases i <;> (try cases ‹BranchOp›) <;> (try cases ‹LoadOp›) <;> (try cases ‹StoreOp›) <;>
    (try cases ‹ImmOp›) <;> (try cases ‹ShiftImmOp›) <;> (try cases ‹ShiftImmWOp›) <;>
    (try cases ‹RegOp›) <;> (try cases ‹RegWOp›) <;> (try cases ‹MulDivOp›) <;>
    (try cases ‹MulDivWOp›) <;> simp only [toRiscv, Option.some.injEq, reduceCtorEq] at h <;>
    subst h <;> rfl

/-- Jolt's decoder rejects the word of `jolt.success`: its opcode is a custom one. -/
private theorem joltDecode_successWord : Decode.joltDecode Decode.joltSuccessWord 0 = none := rfl

/-- A 32-bit word encodes at most one base instruction. Jolt's decoder is a function, distinct
base instructions have distinct decoded forms, and the decoder rejects the word of
`jolt.success`.
In Lean: two instructions that `SourceDecodes` accepts for the same word are equal.
`crates/binary-jolt-isa/src/decode.rs::decode_instruction` -/
theorem sourceDecodes_unique {bits : BitVec 32} {i j : Instr} (first : SourceDecodes bits i)
    (second : SourceDecodes bits j) : i = j := by
  unfold SourceDecodes at first second
  by_cases hi : i = .success <;> by_cases hj : j = .success
  · rw [hi, hj]
  · simp only [hi, hj, ↓reduceIte] at first second
    obtain ⟨_, _, decoded⟩ := second
    rw [first, joltDecode_successWord] at decoded
    cases decoded
  · simp only [hi, hj, ↓reduceIte] at first second
    obtain ⟨_, _, decoded⟩ := first
    rw [second, joltDecode_successWord] at decoded
    cases decoded
  · simp only [hi, hj, ↓reduceIte] at first second
    obtain ⟨riscv, forward, decoded⟩ := first
    obtain ⟨riscv', forward', decoded'⟩ := second
    obtain rfl : riscv = riscv' := Option.some.inj (decoded.symm.trans decoded')
    exact Option.some.inj ((ofRiscv_toRiscv forward).symm.trans (ofRiscv_toRiscv forward'))

/-- Sail fetches a word only at an even PC. At an odd PC its `fetch` reports a misaligned
address instead.
`third-party/sail-riscv-lean/LeanRV64D/Fetch.lean::fetch` -/
theorem pc_even_of_fetchesWord {s : SailState} {pc : Word} {bits : BitVec 32}
    (fetches : FetchesWord s pc bits) : pc.getLsbD 0 = false := by
  obtain ⟨hpc, hf⟩ := fetches
  have pcS := readReg_eq_of_get? Register.PC s _ hpc
  unfold fetch SailME.run Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run at hf
  cases h0 : pc.getLsbD 0
  · rfl
  · simp [h0, get_config_rvfi, pcS, ext_fetch_check_pc, Sail.BitVec.access,
      ← BitVec.getLsbD_eq_getElem, bind, EStateM.bind, pure, EStateM.pure, EStateM.map,
      ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift,
      MonadLift.monadLift, liftM, monadLift, Functor.map, orM, andM, toBool, bne, BEq.beq,
      Functions.not] at hf

/-- The base instructions that may jump: `JAL`, `JALR` and the six branches. -/
private def Jumps : Instr → Prop
  | .jal .. | .jalr .. | .branch .. => True
  | _ => False

/-- Sail's execute clause of a straight-line instruction of `S1` does what `exec` does at any
PC. Such an instruction writes at most one register and falls through to `σ.pc + 4`. -/
private theorem straight_simulation {prog : Program} {image : ℕ → Option (BitVec 8)}
    {w : Window K} {σ τ : State K} {i : Instr} (inS1 : i.inS1 = true)
    (ordinary : i ≠ .ecall ∧ i.isHalt = false) (straight : ¬ Jumps i)
    (executes : exec w i σ = some τ) : ExecuteSimulates prog image w σ τ i := by
  intro ast s h ha hn
  have write : ∀ {rd : Reg} {v : Word},
      execute ast s = .ok RETIRE_SUCCESS (stateAfterWrite s (.Regidx rd) v) →
      some (σ.next rd v) = some τ →
      ∃ t, execute ast s = .ok RETIRE_SUCCESS t ∧
        Represents prog image w { τ with pc := σ.pc } t ∧
        t.regs.get? Register.nextPC = some τ.pc := by
    rintro rd v run next
    obtain rfl := Option.some.inj next
    exact ⟨_, run, writeback_simulates h rd v hn⟩
  cases i with
  | lui rd imm =>
    simp only [Matches, toRiscv, RiscvInstruction.Matches] at ha; subst ast
    exact write (execute_lui_run s rd imm) executes
  | auipc rd imm =>
    simp only [Matches, toRiscv, RiscvInstruction.Matches] at ha; subst ast
    exact write (execute_auipc_run s rd imm σ.pc h.pc) executes
  | addiw rd rs1 imm =>
    simp only [Matches, toRiscv, RiscvInstruction.Matches] at ha; subst ast
    exact write (execute_addiw_run s rs1 rd imm _ (h.read rs1)) executes
  | opImm op rd rs1 imm =>
    cases op <;> simp only [Matches, toRiscv, RiscvInstruction.Matches] at ha <;> subst ast
    · exact write (execute_addi_run s rs1 rd imm _ (h.read rs1)) executes
    · exact write (execute_slti_run s rs1 rd imm _ (h.read rs1)) executes
    · exact write (execute_sltiu_run s rs1 rd imm _ (h.read rs1)) executes
    · exact write (execute_xori_run s rs1 rd imm _ (h.read rs1)) executes
    · exact write (execute_ori_run s rs1 rd imm _ (h.read rs1)) executes
    · exact write (execute_andi_run s rs1 rd imm _ (h.read rs1)) executes
  | op op rd rs1 rs2 =>
    cases op <;> simp [Instr.inS1] at inS1 <;>
      simp only [Matches, toRiscv, RiscvInstruction.Matches] at ha <;> subst ast
    · exact write (execute_add_run s rs1 rs2 rd _ _ (h.read rs1) (h.read rs2)) executes
    · exact write (execute_sub_run s rs1 rs2 rd _ _ (h.read rs1) (h.read rs2)) executes
    · exact write (execute_slt_run s rs1 rs2 rd _ _ (h.read rs1) (h.read rs2)) executes
    · exact write (execute_sltu_run s rs1 rs2 rd _ _ (h.read rs1) (h.read rs2)) executes
    · exact write (execute_xor_run s rs1 rs2 rd _ _ (h.read rs1) (h.read rs2)) executes
    · exact write (execute_or_run s rs1 rs2 rd _ _ (h.read rs1) (h.read rs2)) executes
    · exact write (execute_and_run s rs1 rs2 rd _ _ (h.read rs1) (h.read rs2)) executes
  | opW op rd rs1 rs2 =>
    cases op <;> simp [Instr.inS1] at inS1 <;>
      simp only [Matches, toRiscv, RiscvInstruction.Matches] at ha <;> subst ast
    · exact write (execute_addw_run s rs1 rs2 rd _ _ (h.read rs1) (h.read rs2)) executes
    · exact write (execute_subw_run s rs1 rs2 rd _ _ (h.read rs1) (h.read rs2)) executes
  | fence =>
    obtain rfl := Option.some.inj executes
    exact ⟨s, execute_fence_run s h.inv ast ha, h, hn⟩
  | ecall => exact (ordinary.1 rfl).elim
  | ebreak | success => simp [Instr.isHalt] at ordinary
  | jal | jalr | branch => exact (straight trivial).elim
  | load | store | shiftImm | shiftImmW | mulDiv | mulDivW => simp [Instr.inS1] at inS1

/-- Sail's execute clause of an ordinary base instruction does what `exec` does, at any even
PC. Read `ExecuteSimulates` as: from a Sail state that represents `σ` before the PC update,
Sail's execute clause retires, its result represents `τ`, and Sail's next PC is `τ.pc`.

Premises: an even PC and even branch and `JAL` offsets keep Sail's jump target even, so Sail
does not trap on it. The empty program is used because the proof reads no code image; a store
may then overwrite any word. -/
theorem executeSimulates_of_even {image : ℕ → Option (BitVec 8)} {w : Window K}
    {σ τ : State K} {i : Instr} (even : σ.pc.getLsbD 0 = false)
    (offset : Run.evenOffset i = true) (ordinary : i ≠ .ecall ∧ i.isHalt = false)
    (executes : exec w i σ = some τ) : ExecuteSimulates (fun _ => none) image w σ τ i := by
  cases hm : i.inM with
  | true => exact execute_simulates_m i hm executes
  | false =>
    rcases i.inS1_or_inS2_or_isAccess hm with hi | hi | hi
    · by_cases jumps : Jumps i
      · refine Machine.Run.control_simulation even offset ?_ executes
        cases i <;> trivial
      · exact straight_simulation hi ordinary jumps executes
    · exact execute_simulates_shift i hi executes
    · cases i with
      | load op rd rs1 imm => exact execute_simulates_load op rd rs1 imm executes
      | store op rs2 rs1 imm =>
        exact execute_simulates_store op rs2 rs1 imm executes (by simp [KeepsWords, CodeWord])
      | _ => contradiction

/-- One Sail step of a fetched base instruction. If a Sail state agrees with the machine state
`σ`, Sail fetches a word that encodes the ordinary instruction `i`, and the machine executes `i`
from `σ` to `τ`, then Sail retires `i` and its next state agrees with `τ`.

The PC need not be aligned. `FetchesWord` gives the fetched word, so no program or code image
is needed. Sail is deterministic, so this next state is the only one.
`third-party/sail-riscv-lean/LeanRV64D/Step.lean::try_step` -/
theorem retires_of_exec {w : Window K} {σ τ : State K} {s : SailState} {bits : BitVec 32}
    {i : Instr} (agrees : StateAgrees w σ s) (fetches : FetchesWord s σ.pc bits)
    (decodes : SourceDecodes bits i) (ordinary : i ≠ .ecall ∧ i.isHalt = false)
    (executes : exec w i σ = some τ) :
    ∃ t, Spec.Retires s t ∧ StateAgrees w τ t := by
  have notSuccess : i ≠ .success := by rintro rfl; simp [Instr.isHalt] at ordinary
  -- The empty program lets the proof reuse writeback and finish without a code image.
  have rep : Rv64i.Represents (fun _ => none) (fun _ => none) w σ s :=
    represents_iff_stateAgrees.mpr ⟨agrees, by simp, by simp [Rv64i.CodeIntact]⟩
  obtain ⟨inc, hinc⟩ := WholeRun.exists_should_inc s agrees.inv
  have flag := rep.setAux Register.minstret_increment inc (Or.inr (Or.inl rfl))
  have fetched := fetch_same agrees (represents_iff_stateAgrees.mp flag).1 rfl fetches
  obtain ⟨ast, hd, ha⟩ := decodes.sail notSuccess _ flag.inv flag.misa
  obtain ⟨u, hu, ru, nu⟩ := executeSimulates_of_even (pc_even_of_fetchesWord fetches)
    (BinaryJoltQed.Run.evenOffset_of_sourceDecodes decodes) ordinary executes ast _
    (rep.prelude inc) ha Std.ExtDHashMap.get?_insert_self
  obtain ⟨t, finish, final⟩ := Rv64i.Represents.finish ru (zero_extend (m := 32) bits) τ.pc nu
  refine ⟨t, ⟨agrees.inv.active, ⟨Step.setReg s Register.minstret_increment inc,
    zero_extend (m := 32) bits, u, ?_, ?_⟩, ?_⟩, (represents_iff_stateAgrees.mp final).1⟩
  · simp only [Spec.prepareRetirement, bind, EStateM.bind,
      readReg_eq_of_get? _ s _ agrees.inv.machine, hinc, Step.writeReg_run]
  · exact Machine.Run.active_retired flag.inv _ flag.pc _ _ fetched hd hu
  · rw [Step.try_step_base 0 s agrees.inv inc hinc σ.pc agrees.pc _ _ fetched hd]
    unfold Step.executeAndFinish Step.executeFull
    simp only [bind, EStateM.bind, hu, RETIRE_SUCCESS, pure, EStateM.pure]
    exact finish

/-- Every base row leaves `Exit` unset. -/
private theorem rowOf_exit (lowestAddress pc : Word) (i : Instr) :
    (rowOf lowestAddress pc i).exit = false := by
  cases i <;> (try cases ‹RegOp›) <;> (try cases ‹RegWOp›) <;> rfl

end Rv64im

/-- The base instruction set satisfies the laws of an instruction set. Decoding is unique,
lowering accepts exactly the enabled instructions and sets no `Exit`, and one machine step of
an ordinary instruction is one retiring Sail step with agreeing states.
`crates/binary-jolt-arith/src/bytecode/lower.rs::Bytecode::source_row` -/
theorem rv64im_lawful : rv64im.Lawful where
  unique := Rv64im.sourceDecodes_unique
  lower_isSome cfg lowestAddress pc i := by
    change (Configured.lower cfg lowestAddress pc i).isSome ↔ (i.inM = true → cfg.m = true)
    cases hm : i.inM <;> cases hc : cfg.m <;> simp [Configured.lower, hm, hc]
  lower_exit {cfg lowestAddress pc i row} lowered := by
    change Configured.lower cfg lowestAddress pc i = some row at lowered
    unfold Configured.lower at lowered
    split at lowered
    · cases lowered
    · obtain rfl := Option.some.inj lowered
      cases i <;> exact Rv64im.rowOf_exit lowestAddress pc _
  sound {_ _ w σ s s' bits i} agrees fetches decodes _ _ ordinary access retired := by
    have retired : Spec.Retires s s' := retired
    have rep : Rv64i.Represents (fun _ => none) (fun _ => none) w σ s :=
      represents_iff_stateAgrees.mpr ⟨agrees, by simp, by simp [Rv64i.CodeIntact]⟩
    obtain ⟨τ, executes⟩ := (Machine.Run.access_iff_exec rep i).mp access
    obtain ⟨t, run, next⟩ := Rv64im.retires_of_exec agrees fetches decodes
      ((Rv64im.role_eq_ordinary_iff i).mp ordinary) executes
    obtain rfl := (EStateM.Result.ok.inj (run.2.2.symm.trans retired.2.2)).2
    exact ⟨τ, executes, next⟩
  complete {_ _ w σ τ s bits i} agrees fetches decodes _ _ ordinary executes _ _ := by
    have rep : Rv64i.Represents (fun _ => none) (fun _ => none) w σ s :=
      represents_iff_stateAgrees.mpr ⟨agrees, by simp, by simp [Rv64i.CodeIntact]⟩
    obtain ⟨t, run, _⟩ := Rv64im.retires_of_exec agrees fetches decodes
      ((Rv64im.role_eq_ordinary_iff i).mp ordinary) executes
    exact ⟨(Machine.Run.access_iff_exec rep i).mpr ⟨τ, executes⟩, t, run⟩

end BinaryJoltQed.Full
