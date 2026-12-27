import BinaryJoltQed.InstructionSet.Sets.Gf128
import BinaryJoltQed.InstructionSet.Laws
import BinaryJoltQed.InstructionSet.Clause
import BinaryJoltQed.Refinement.Simulation
import BinaryJoltQed.Ext.Gf128.Proofs.Decode
import BinaryJoltQed.Ext.Gf128.Proofs.Step

/-!
# The laws of the Xgf128 instruction set

`gf128Set_lawful` proves the five laws of `InstructionSet.Lawful` for `gf128Set`.

* A word encodes at most one Xgf128 instruction, because the decoder is a function.
* Lowering accepts exactly the instructions of a configuration with Xgf128, and never sets `Exit`.
* The execute clause `Gf128Set.execute`, wrapped in Sail's step prelude and finish, always
  retires. Its next state agrees with the machine step `Gf128Set.exec` (`retires_of_agrees`).

Sail has no model of Xgf128, so `sound` and `complete` compare the machine step with this clause.
The clause reads and writes Sail's own integer registers, and Sail's own code updates the PC and
`minstret`. The laws thus say that the machine step and the clause keep the two states in
agreement (`StateAgrees`). Agreement covers the PC, the registers, the window of RAM and a few
fixed machine registers. It is not equality of the whole Sail state. That the clause computes
the intended field operation is a matter of reading it: it applies `Ext.Gf128.Op.eval` to the
three pairs.

The clause reads neither the fetched word nor the PC alignment. So `retires_of_agrees` needs only
agreement. The laws of `Lawful` still carry their premises: `FetchesWord`, decoding, the
configuration flag, and in `complete` two word-aligned PCs. The proof here does not use them.
-/

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions
open BinaryJoltQed.Rv64i (State Window Word Gpr write_get)
open BinaryJoltQed.Ext.Gf128 (Instr Pair)
open BF128Ghash

noncomputable section

namespace BinaryJoltQed.Full

namespace Gf128Set

variable {K : ℕ} {prog : Rv64i.Program} {image : ℕ → Option (BitVec 8)}

/-- The machine step writes the high word and then the low word of the result to the pair `rd`,
and advances the PC by 4. The result is `i.result σ.regs`, read as a 128-bit value. The writes use
`State.write`, the form that the Sail refinement lemmas take. -/
theorem exec_eq_write (i : Instr) (σ : State K) :
    exec i σ =
      { (σ.write i.rd.high (Ext.Gf128.highHalf (i.result σ.regs).toBitVec)).write i.rd.low
          (Ext.Gf128.lowHalf (i.result σ.regs).toBitVec) with pc := σ.pc + 4 } := by
  obtain ⟨pc, regs, ram⟩ := σ
  have low := i.rd.valid.1
  have high := i.rd.high_ne_zero
  have apart := i.rd.high_ne_low i.rd
  simp only [exec, State.write, low, high, ite_false, State.mk.injEq, true_and, and_true]
  funext r
  by_cases hl : r = i.rd.low
  · subst hl
    simp [Ext.Gf128.step, Ext.Gf128.writePair]
  · by_cases hh : r = i.rd.high
    · subst hh
      simp [Ext.Gf128.step, Ext.Gf128.writePair, apart]
    · simp [Ext.Gf128.step, Ext.Gf128.writePair, hl, hh]

/-- Sail reads a register pair as the field element that the machine state holds there. The read
changes no state. The premise `Represents` gives Sail's value of every register. -/
theorem sailReadPair_run {w : Window K} {σ : State K} {s : SailState}
    (h : Rv64i.Represents prog image w σ s) (p : Pair) :
    sailReadPair p s = .ok (Ext.Gf128.readPair σ.regs p) s := by
  have low : σ.read p.low = σ.regs p.low := by
    unfold State.read
    split
    · exact absurd ‹_› p.valid.1
    · rfl
  have high : σ.read p.high = σ.regs p.high := by
    unfold State.read
    split
    · exact absurd ‹_› p.high_ne_zero
    · rfl
  simp only [sailReadPair, bind, EStateM.bind, h.read, low, high, pure, EStateM.pure,
    Ext.Gf128.readPair]

/-- Sail writes a register pair as two writes of `stateAfterWrite`: the high word, then the low
word. -/
theorem sailWritePair_run (s : SailState) (p : Pair) (v : ConcreteBF128Ghash) :
    sailWritePair p v s = .ok ()
      (stateAfterWrite (stateAfterWrite s (.Regidx p.high) (Ext.Gf128.highHalf v.toBitVec))
        (.Regidx p.low) (Ext.Gf128.lowHalf v.toBitVec)) := by
  simp only [sailWritePair, bind, EStateM.bind, wX_bits_stateAfterWrite]

/-- The execute clause retires and writes the result `i.result σ.regs` to the pair `rd`. Here the
Sail state represents the machine state `σ`, so the clause reads the registers of `σ`. -/
theorem execute_run {w : Window K} {σ : State K} {s : SailState}
    (h : Rv64i.Represents prog image w σ s) (i : Instr) :
    execute i s = .ok (.Retire_Success ())
      (stateAfterWrite
        (stateAfterWrite s (.Regidx i.rd.high) (Ext.Gf128.highHalf (i.result σ.regs).toBitVec))
        (.Regidx i.rd.low) (Ext.Gf128.lowHalf (i.result σ.regs).toBitVec)) := by
  simp only [execute, bind, EStateM.bind, sailReadPair_run h, sailWritePair_run, pure,
    EStateM.pure, Ext.Gf128.Instr.result]

/-- **One Sail step of an Xgf128 instruction.** If a Sail state agrees with the machine state `σ`,
the hart retires the instruction along its clause. The next Sail state agrees with
`exec i σ`.

The word `bits` is only recorded by Sail's finish. Neither the clause nor the finish reads it, so
any word works. Sail's finish copies the next PC `σ.pc + 4` into the PC, as `exec` does.
`third-party/sail-riscv-lean/LeanRV64D/Step.lean::try_step` -/
theorem retires_of_agrees {w : Window K} {σ : State K} {s : SailState} (bits : BitVec 32)
    (i : Instr) (agrees : StateAgrees w σ s) :
    ∃ t, InstructionSet.RetiresBy bits s t (some (execute i)) ∧ StateAgrees w (exec i σ) t := by
  have rep : Rv64i.Represents (fun _ => none) (fun _ => none) w σ s :=
    represents_iff_stateAgrees.mpr ⟨agrees, by simp, by simp [Rv64i.CodeIntact]⟩
  obtain ⟨inc, hinc⟩ := WholeRun.exists_should_inc s agrees.inv
  have pre := rep.prelude inc
  have next : (Step.preludeState s inc σ.pc 4).regs.get? Register.nextPC = some (σ.pc + 4) :=
    Std.ExtDHashMap.get?_insert_self
  have written := (pre.write i.rd.high (Ext.Gf128.highHalf (i.result σ.regs).toBitVec)).write
    i.rd.low (Ext.Gf128.lowHalf (i.result σ.regs).toBitVec)
  have keep := (write_get _ i.rd.low (Ext.Gf128.lowHalf (i.result σ.regs).toBitVec) Register.nextPC
    (by simp [Gpr, Step.JoltWritable])).trans
    ((write_get _ i.rd.high (Ext.Gf128.highHalf (i.result σ.regs).toBitVec) Register.nextPC
      (by simp [Gpr, Step.JoltWritable])).trans next)
  obtain ⟨t, finish, final⟩ := Rv64i.Represents.finish written bits (σ.pc + 4) keep
  refine ⟨t, ⟨agrees.inv.active, _, _, InstructionSet.prepare_run agrees hinc, execute_run pre i,
    finish⟩, ?_⟩
  rw [exec_eq_write]
  exact (represents_iff_stateAgrees.mp final).1

end Gf128Set

/-- A word encodes an Xgf128 instruction exactly when it is that instruction's encoding
`Instr.encode`. A later union of instruction sets uses this to show that the words of two
sets are disjoint.
`crates/binary-jolt-isa/src/binary_multiply.rs::BinaryMultiply::from_key` -/
theorem gf128Set_decodes_iff (bits : BitVec 32) (i : Instr) :
    gf128Set.Decodes bits i ↔ bits = i.encode :=
  Ext.Gf128.decode_eq_some_iff

/-- **The Xgf128 instruction set satisfies the laws of an instruction set.** Decoding is unique.
Lowering accepts exactly the configurations with Xgf128 and sets no `Exit`. One machine step is
one retiring Sail step along the execute clause, with agreeing states.
`crates/binary-jolt-arith/src/bytecode/lower.rs::Bytecode::family_row` -/
theorem gf128Set_lawful : gf128Set.Lawful := by
  constructor
  · intro bits i j first second
    exact Option.some.inj (first.symm.trans second)
  · intro cfg lowestAddress pc i
    change (Gf128Set.lower cfg pc i).isSome ↔ cfg.xgf128 = true
    cases h : cfg.xgf128 <;> simp [Gf128Set.lower, h]
  · intro cfg lowestAddress pc i row lowered
    change Gf128Set.lower cfg pc i = some row at lowered
    unfold Gf128Set.lower at lowered
    split at lowered
    · obtain rfl := Option.some.inj lowered
      rfl
    · cases lowered
  · intro _ _ w σ s s' bits i agrees _ _ _ _ _ _ retired
    obtain ⟨t, run, next⟩ := Gf128Set.retires_of_agrees bits i agrees
    obtain rfl := InstructionSet.retiresBy_some_unique retired run
    exact ⟨_, rfl, next⟩
  · intro _ _ w σ τ s bits i agrees _ _ _ _ _ _ _ _
    obtain ⟨t, run, _⟩ := Gf128Set.retires_of_agrees bits i agrees
    exact ⟨trivial, t, run⟩

end BinaryJoltQed.Full
