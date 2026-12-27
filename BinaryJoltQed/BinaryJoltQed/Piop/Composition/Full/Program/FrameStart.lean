import BinaryJoltQed.Piop.Composition.Full.Program.FrameRows
import BinaryJoltQed.Piop.Ports.Proofs.Run.MachineStart
import BinaryJoltQed.Piop.Composition.Full.Program.Proofs.LayoutBounds

/-!
# The start and code-protection facts of a frame

The epoch-1 replay starts from a Sail state that represents the first machine state. It also
needs every code word to be protected. `Constraints.Run.Epoch1.startAndCodeOfBase` proves both
on a checked base, which holds a public program. A committed key has no such base. This module
proves the same two facts from a frame, its initial RAM and rows that list the program.

The frame's layout facts replace the base's admission facts:

* `Frame.bounds`, the public memory bounds, puts the RAM window above the I/O region.
* `Frame.protectedOf`, the protected words, covers the code extent from the PC base.

The rows give the code facts. Their PC base is the frame's, and their valid rows lie below the
frame's extent (`TextRows`).

## Main statements

* `Frame.initialMemory_get?`: the initial Sail memory holds the frame's RAM image.
* `startAndCodeOfFrame`: the frame's initial state represents the first machine state, and
  protection covers every code word.
-/

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Program

open BinaryJoltQed.Protocol (ProtectedWord)
open BinaryJoltQed.Protocol.Tables (PublicRows)
open BinaryJoltQed.Run (initialState pc_of_rowIndex)
open BinaryJoltQed.Rv64i (CodeWord Program Reg Represents State Word)
open BinaryJoltQed.Spec (initialDevice wordByte)
open BinaryJoltQed.Spec.Full.Epoch1 (Frame noRows)

variable {cfg : Bytecode.Configuration} (frame : Frame) (memory : ℕ → BitVec 64)

/-- The public memory bounds start the RAM window at the layout's lowest address, at or above
the base of the platform I/O region.
`crates/binary-jolt-verifier/src/statement.rs::Statement::check_device` -/
private theorem frameWindow :
    frame.lowestAddress.toNat = frame.memoryLayout.lowestAddress ∧
      WholeRun.ioRegion.base.toNat ≤ frame.lowestAddress.toNat := by
  have memory := frame.bounds
  have checked : frame.lowestAddress.toNat = frame.memoryLayout.lowestAddress ∧
      ∃ layout, frame.memoryLayout.canonical = .ok layout ∧
        layout.words = frame.memoryLayout.words := by
    unfold Spec.Full.Epoch1.memoryBoundsChecked at memory
    cases hc : frame.memoryLayout.canonical <;>
      simp only [hc, Except.mapError, bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw] at memory
    · cases memory
    split at memory
    · cases memory
    split at memory
    · cases memory
    exact ⟨not_not.mp (by assumption), _, rfl, not_not.mp (by assumption)⟩
  obtain ⟨origin, layout, hc, words⟩ := checked
  have h := Verifier.Transcript.MemoryLayout.canonical_lowestAddress_ge hc
  simp only [Verifier.Transcript.MemoryLayout.words, List.cons.injEq] at words
  refine ⟨origin, ?_⟩
  rw [origin]
  change 2 ^ 30 ≤ _
  unfold Verifier.Transcript.MemoryLayout.lowestAddress at h ⊢
  rw [words.2.2.1, words.2.2.2.2.2.1] at h
  exact h

/-- **The initial Sail memory holds the frame's RAM image.** At every address, the byte that
the initial memory stores is the byte of the RAM image, and both are absent outside the window.
Both sides are Lean definitions, `Frame.initialMemory` and `Frame.ramImage`. Each reads the
initial RAM words that the value stage evaluates.
`stages/memory/value/val_evaluation.rs::RamValEvaluation::with_advice_eval` -/
theorem _root_.BinaryJoltQed.Spec.Full.Epoch1.Frame.initialMemory_get? (address : ℕ) :
    (frame.initialMemory memory).get? address = frame.ramImage memory address := by
  rw [Std.ExtHashMap.get?_eq_getElem?]
  unfold Spec.Full.Epoch1.Frame.initialMemory Spec.Full.Epoch1.Frame.ramImage
  dsimp only [Spec.Full.Epoch1.Frame.ramByteAddress, Nat.mul_zero, Nat.add_zero]
  split
  · rename_i inside
    apply Std.ExtHashMap.getElem?_ofList_of_mem (BEq.rfl : _ == _)
    · apply List.pairwise_flatMap.mpr
      constructor
      · intro word _
        apply List.pairwise_map.mpr
        apply List.pairwise_lt_range.imp
        intro first second earlier
        simp only [beq_eq_false_iff_ne]
        omega
      · apply (List.pairwise_lt_finRange _).imp
        intro first second earlier low lowMem high highMem
        obtain ⟨firstByte, firstBound, rfl⟩ := List.mem_map.mp lowMem
        obtain ⟨secondByte, _, rfl⟩ := List.mem_map.mp highMem
        simp only [beq_eq_false_iff_ne]
        have := List.mem_range.mp firstBound
        omega
    · let offset := address - frame.lowestAddress.toNat
      let word : Fin (2 ^ frame.logKRam) := ⟨offset / 8, inside.2⟩
      apply List.mem_flatMap.mpr
      refine ⟨word, List.mem_finRange _, List.mem_map.mpr
        ⟨offset % 8, List.mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩⟩
      exact Prod.ext (by dsimp [word, offset]; omega) rfl
  · rename_i outside
    apply Std.ExtHashMap.getElem?_ofList_of_contains_eq_false
    apply Bool.eq_false_iff.mpr
    intro present
    obtain ⟨entry, inImage, atAddress⟩ := List.mem_map.mp (List.contains_iff_mem.mp present)
    obtain ⟨word, _, inWord⟩ := List.mem_flatMap.mp inImage
    obtain ⟨byte, inRange, rfl⟩ := List.mem_map.mp inWord
    have byteBound := List.mem_range.mp inRange
    dsimp only at atAddress
    apply outside
    omega

/-- The platform setup leaves architectural integer registers at their reset values. -/
private theorem frameLookup (r : Register)
    (h : ¬Step.Overlaid r ∧ Register.htif_tohost_base ≠ r ∧ Register.misa ≠ r ∧
      Register.pma_regions ≠ r ∧ Register.minstret_increment ≠ r ∧ Register.minstret ≠ r ∧
      Register.PC ≠ r) :
    (frame.initial memory).regs.get? r =
      some (initialRegisterValue frame.metadata.entryPc.toBitVec 0 r) := by
  obtain ⟨ho, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  simp only [Spec.Full.Epoch1.Frame.initial, WholeRun.sailRegs, Step.setReg_get?_ne _ _ h₁,
    Step.setReg_get?_ne _ _ h₂, Step.setReg_get?_ne _ _ h₃, Step.setReg_get?_ne _ _ h₄,
    Step.setReg_get?_ne _ _ h₅, Step.setReg_get?_ne _ _ h₆,
    Step.systemProject_get?_of_not_overlaid _ ho, init_state_register]
  rfl

/-- All integer-register reads return zero in the frame's initial state. -/
private theorem frameRegisters (r : Reg) :
    rX_bits (.Regidx r) (frame.initial memory) = .ok 0 (frame.initial memory) := by
  simp only [rX_bits, rX, regval_from_reg]
  split <;> simp only [bind, EStateM.bind, pure, EStateM.pure]
  · rfl
  all_goals
    rw [readReg_eq_of_get? _ (frame.initial memory) _ (frameLookup frame memory _
      (by unfold Step.Overlaid; decide))]
    rfl

/-- The registers, flags and control state of the frame's initial state, as `Represents` needs
them. -/
private theorem frameStateAgrees {src : Program}
    (decodes : ∀ pc i, src pc = some i → Rv64i.CodeAt (frame.ramImage memory) pc i) :
    Represents src (frame.ramImage memory) (frame.ramWindow cfg)
      (initialState (frame.pub noRows memory)) (frame.initial memory) := by
  let entry : Word := frame.metadata.entryPc.toBitVec
  let device := initialDevice
  let tape : JoltAdviceTape := ⟨#[], 0⟩
  let jt := init_state entry #[] device tape
  let t := WholeRun.sailRegs jt entry 0 false
  let u := Step.setReg t Register.htif_tohost_base none
  have ht : Step.StepInvariant t :=
    WholeRun.stepInvariant_sailRegs jt (WholeRun.stepInvariant_init_state _ _ _ _) _ _ _
  have hs : Step.StepInvariant (frame.initial memory) := WholeRun.stepInvariant_withMem
    (ht.setReg Register.htif_tohost_base none (by simp [Step.invariantReg])) _
  refine
    { pc := ?_
      regs := ?_
      ram := ?_
      code := decodes
      intact := fun _ _ _ _ _ _ hv => (frame.initialMemory_get? memory _).trans hv
      inv := hs
      misa := ?_
      htif := Std.ExtDHashMap.get?_insert_self
      pma := ?_
      window := (frameWindow frame).2
      mprv := ?_ }
  · change u.regs.get? Register.PC = _
    simp only [u, t, WholeRun.sailRegs, Step.setReg_get?_ne _ _
      (show Register.htif_tohost_base ≠ Register.PC by decide), Step.setReg_get?_ne _ _
      (show Register.misa ≠ Register.PC by decide), Step.setReg_get?_ne _ _
      (show Register.pma_regions ≠ Register.PC by decide), Step.setReg_get?_ne _ _
      (show Register.minstret_increment ≠ Register.PC by decide), Step.setReg_get?_ne _ _
      (show Register.minstret ≠ Register.PC by decide)]
    change _ = some frame.metadata.entryPc.toBitVec
    exact Std.ExtDHashMap.get?_insert_self
  · intro r hr
    simpa only [State.read, ite_eq_right hr, initialState] using frameRegisters frame memory r
  · intro k b hb
    change (frame.initialMemory memory).get? (frame.lowestAddress.toNat + 8 * k.val + b) =
      some ((frame.initialRam memory k >>> (8 * b)).setWidth 8)
    rw [frame.initialMemory_get? memory]
    have hk := k.isLt
    simp only [Spec.Full.Epoch1.Frame.ramImage, Spec.Full.Epoch1.Frame.ramByteAddress, wordByte,
      Nat.mul_zero, Nat.add_zero, Nat.add_assoc, Nat.add_sub_cancel_left, Nat.le_add_right,
      show (8 * k.val + b) / 8 = k.val by omega, show (8 * k.val + b) % 8 = b by omega,
      hk, and_self, ↓reduceDIte]
  · change u.regs.get? Register.misa = _
    rw [Step.setReg_get?_ne _ _ (by decide : Register.htif_tohost_base ≠ Register.misa)]
    exact Std.ExtDHashMap.get?_insert_self
  · change u.regs.get? Register.pma_regions = _
    rw [Step.setReg_get?_ne _ _ (by decide : Register.htif_tohost_base ≠ Register.pma_regions)]
    change (WholeRun.sailRegs jt entry 0 false).regs.get? Register.pma_regions = _
    unfold WholeRun.sailRegs
    rw [Step.setReg_get?_ne _ _ (by decide : Register.misa ≠ Register.pma_regions)]
    exact Std.ExtDHashMap.get?_insert_self
  · refine ⟨0x1800#64, ?_, by decide⟩
    change u.regs.get? Register.mstatus = _
    rw [Step.setReg_get?_ne _ _ (by decide : Register.htif_tohost_base ≠ Register.mstatus)]
    change (WholeRun.sailRegs jt entry 0 false).regs.get? Register.mstatus = _
    unfold WholeRun.sailRegs
    rw [Step.setReg_get?_ne _ _ (by decide : Register.misa ≠ Register.mstatus),
      Step.setReg_get?_ne _ _ (by decide : Register.pma_regions ≠ Register.mstatus),
      Step.setReg_get?_ne _ _ (by decide : Register.minstret_increment ≠ Register.mstatus),
      Step.setReg_get?_ne _ _ (by decide : Register.minstret ≠ Register.mstatus),
      Step.setReg_get?_ne _ _ (by decide : Register.PC ≠ Register.mstatus)]
    unfold System.systemProject
    rw [System.extDHashMap_get?_insert_of_ne (written := Register.reservation_width)
        (read := Register.mstatus) _ _ (by decide),
      System.extDHashMap_get?_insert_of_ne (written := Register.reservation_addr)
        (read := Register.mstatus) _ _ (by decide),
      System.extDHashMap_get?_insert_of_ne (written := Register.reservation_valid)
        (read := Register.mstatus) _ _ (by decide), Std.ExtDHashMap.get?_insert_self]
    simp only [jt, init_state]
    decide

/-- **The frame's start and code-protection facts.** Take rows `P` that list a base program
`src`, with the bytes of the frame's RAM image at `memory`. Let their PC base be the frame's,
and their valid rows lie below the frame's extent. Then two facts hold.

* The frame's initial Sail state represents the first machine state of the frame's rows.
* Every RAM word that holds a byte of a listed instruction is protected.

This is `startAndCodeOfBase` for a frame. The frame's memory bounds and protected words replace
the base's admission facts.

Why each premise is there:
* `rows`: each listed instruction has a valid row and its bytes in the image.
* `base`: protection is computed from the frame's PC base, so the rows must use it too.
* `text`: protection covers only rows below the extent.
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::RamProtection::draw`,
`crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::check_finish` -/
theorem startAndCodeOfFrame {a : ℕ} {P : PublicRows a frame.logKBytecode} {src : Program}
    (rows : ReadRowsLower Full.rv64im cfg frame.lowestAddress P (frame.ramImage memory) src)
    (base : P.pcBase = frame.metadata.pcBase.toBitVec) (text : TextRows frame.extent P) :
    Represents src (frame.ramImage memory) (frame.ramWindow cfg)
        (initialState (frame.pub noRows memory)) (frame.initial memory) ∧
      ∀ k, CodeWord src (frame.ramWindow cfg) k → ProtectedWord frame.protectedWords k := by
  obtain ⟨origin, -⟩ := frameWindow frame
  refine ⟨frameStateAgrees frame memory rows.program.decodes, ?_⟩
  rintro word ⟨pc, i, hi, byte, hb, hw⟩
  obtain ⟨k, _, hk, _, stored⟩ := rows.program.lowers pc i hi
  have he := text.below k stored.valid
  have hfit := rows.range.fits
  have hkLt := k.isLt
  have hpc : pc.toNat = P.pcBase.toNat + 4 * k.val := by
    rw [← pc_of_rowIndex rows.range hk, PublicRows.pc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hbase : P.pcBase.toNat = frame.metadata.pcBase.toNat := by
    rw [base]
    rfl
  refine Verifier.protectedWordsOf_covers_code _ _ _ _ frame.protectedOf word (pc.toNat + byte)
    ?_ ?_ ?_
  · omega
  · omega
  · rw [← origin]
    exact hw

end BinaryJoltQed.Piop.Composition.Full.Program
