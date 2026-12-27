import BinaryJoltQed.Spec.Defs.Relation.PublicRun
import BinaryJoltQed.Verifier.Memory
import BinaryJoltQed.Verifier.CodeCoverage.Ranges
import BinaryJoltQed.Run.Bridge.Program

/-!
# The Sail start state and the protection of the code at an admitted base

A halting public run starts in the Sail state `Spec.Epoch1.initial base`: the program entry
PC, zero integer registers, empty advice, HTIF disabled and the base's initial RAM image. The
lift of a proved table of the plain RV64I PIOP to a Sail run (`rv64iPre_admissibleSailRun` in
`Piop/Stages/Sail/CoreLift.lean`) takes two facts about this start as premises, and
`AdmittedMatchesInstance.startFacts` (`Piop/Stages/Sail/InstanceLink.lean`) moves them to the
admitted context.

* The start represents the machine's initial state over the admitted listing: the PC, the
  registers and the RAM window agree, the listing is the code in memory, and the RAM window
  starts at or above `2^30`, the base of the platform's I/O region (`WholeRun.ioRegion`).
* Every RAM word that holds a byte of a listed instruction is protected, so the RAM checks of
  the protocol keep the code unchanged during the run.

Both facts use only the statement checks of admission (`Spec.BaseAdmitted`), the source listing
and the memory check `Spec.checkMemoryBounds`. The memory check equates the program's lowest
address with the lowest address of the memory layout, which is where the protected word
intervals are clipped, and it makes the layout canonical, which puts the lowest address at
`2^30` or above.

## Main statements

* `canonicalLayout_lowestAddress_ge`: a canonical layout's lowest address is at least `2^30`.
* `validRow_lt_extent`: a valid row of the program table lies below the table's extent.
* `codeByte_protectedWord`: a RAM word that holds a code byte is protected.
* `baseInitialMemory_get?`: the Sail memory at the start is the base's RAM image.
* `startAndCodeOfBase`: the start represents the initial machine state, and every code word
  is protected.

## Implementation notes

The three bounds `canonicalLayout_lowestAddress_ge`, `validRow_lt_extent` and
`codeByte_protectedWord` are proved here from the definitions of `Verifier.Memory`, so that the
stage layer does not import the configured composition
(`Piop/Composition/Full/Program/Proofs/LayoutBounds.lean`), which proves the same facts.
-/

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions

namespace BinaryJoltQed.Piop.Stages

open BinaryJoltQed.Protocol (ProtectedWord)
open BinaryJoltQed.Protocol.Tables (PublicRows)
open BinaryJoltQed.Verifier (BytecodeRows checkedSum nextPow2 protectedWordsOf protected_merge
  ramStart)
open BinaryJoltQed.Run (initialState pc_of_rowIndex)
open BinaryJoltQed.Rv64i (CodeWord Program Reg Represents State Word)
open BinaryJoltQed.Spec (initialDevice initialMemory ramByteAddress ramImage ramWindow wordByte)

/-- A checked sum is exact and fits a platform word. -/
private theorem layoutSum_ok {xs : List ℕ} {v : ℕ} (h : checkedSum xs = .ok v) :
    v = xs.sum ∧ v < 2 ^ 64 := by
  unfold checkedSum at h
  split at h <;> cases h
  exact ⟨rfl, by assumption⟩

/-- The power-of-two I/O region is smaller than `RAM_START_ADDRESS`, so at most `2^30`. -/
private theorem layoutIoSize_le {size bytes : ℕ}
    (hs : checkedSum [8 * nextPow2 size] = .ok bytes) (hb : ¬ramStart ≤ bytes) :
    bytes ≤ 2 ^ 30 := by
  obtain ⟨rfl, _⟩ := layoutSum_ok hs
  simp only [List.sum_singleton, ramStart, nextPow2] at hb ⊢
  split
  · decide
  · rename_i h
    rw [ite_eq_right h] at hb
    by_cases he : Nat.log2 (size - 1) + 1 ≤ 27
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) he
      omega
    · have := Nat.pow_le_pow_right (by decide : 0 < 2)
        (by omega : 28 ≤ Nat.log2 (size - 1) + 1)
      omega

/-- **A canonical layout's lowest address is at least `2^30`.** The lowest address is the
smaller start of the two advice segments. Both start inside the I/O region, at or above
`RAM_START_ADDRESS` minus the region's size, and that size is a power of two below `2^31`.

Why it matters: the RAM window then starts at or above `WholeRun.ioRegion.base = 2^30`, as
`Represents` requires.
`crates/binary-jolt-verifier/src/statement.rs::Statement::check_device` -/
theorem canonicalLayout_lowestAddress_ge {m layout : Verifier.Transcript.MemoryLayout}
    (hc : m.canonical = .ok layout) : 2 ^ 30 ≤ layout.lowestAddress := by
  unfold Verifier.Transcript.MemoryLayout.canonical at hc
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hc
  repeat' split at hc
  all_goals cases hc
  all_goals
    simp only [Verifier.Transcript.MemoryLayout.lowestAddress, Nat.toUInt64,
      UInt64.toNat_ofNat', ramStart]
    rename_i hsize hlt _ _ _ hsum _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    have bound := layoutIoSize_le hsize hlt
    have add := layoutSum_ok hsum
    simp only [List.sum_cons, List.sum_nil, ramStart] at add
    omega

/-- **A valid row lies below the extent.** Let row `k` of the program table be inside the table
and carry the valid flag, bit 2 of its flags. Then `k` is below the table's extent, the number
of rows up to the last valid one.

Why it matters: the extent bounds the code range, so the bytes of a valid row are code bytes.
`crates/binary-jolt-arith/src/bytecode/table.rs::Bytecode::extent` -/
theorem validRow_lt_extent (rows : BytecodeRows) (k : ℕ)
    (hk : k < rows.flags.size) (hv : (rows.flags.getD k 0).toBitVec.getLsbD 2 = true) :
    k < rows.extent := by
  unfold BytecodeRows.extent
  generalize rows.flags.size = n at hk ⊢
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    split
    · exact hk
    · have hne : k ≠ n := by rintro rfl; contradiction
      exact ih (by omega)

/-- **A word that holds a code byte is protected.** Let `protectedWordsOf` succeed on the
layout `m`, the PC base `pc` and `extent` rows, with result `ws`. Let the address `a` lie in
the code range `[pc, pc + 4 extent)`, and let RAM word `k` hold `a`, at eight bytes per word
from the layout's lowest address. Then `k` lies in one of the protected intervals `ws`.

Why it matters: the RAM checks keep protected words unchanged, so no store of the run can
change an instruction.
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::RamProtection::draw` -/
theorem codeByte_protectedWord {n : ℕ} (m : Verifier.Transcript.MemoryLayout) (pc extent : ℕ)
    (ws : List (ℕ × ℕ)) (hp : protectedWordsOf m pc extent (2 ^ n) = .ok ws)
    (k : Fin (2 ^ n)) (a : ℕ) (hlo : pc ≤ a) (hhi : a < pc + 4 * extent)
    (hword : m.lowestAddress + 8 * k.val ≤ a ∧ a < m.lowestAddress + 8 * k.val + 8) :
    ProtectedWord ws k := by
  unfold protectedWordsOf at hp
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hp
  split at hp
  · cases hp
  split at hp
  · cases hp
  split at hp
  · cases hp
  cases hp
  apply protected_merge
  · intro r hr
    obtain ⟨x, _, hx⟩ := List.mem_filterMap.mp hr
    split at hx
    · cases hx
      simp only
      omega
    · cases hx
  · let s := max pc m.lowestAddress
    let e := min (pc + 4 * extent) (m.lowestAddress + 8 * 2 ^ n)
    have hs : s ≤ a := by dsimp [s]; omega
    have he : a < e := by dsimp [e]; omega
    refine ⟨((s - m.lowestAddress) / 8, (e - m.lowestAddress + 7) / 8), ?_, ?_⟩
    · exact List.mem_filterMap.mpr ⟨(pc, pc + 4 * extent), List.mem_cons_self,
        ite_eq_left (hs.trans_lt he)⟩
    · simp only
      omega

variable {cfg : Bytecode.Configuration}

/-- **The Sail memory at the start is the RAM image.** At every address `a`, the initial Sail
memory map of the base holds the byte `ramImage base a`: byte `b` of initial RAM word `w` at
address `lowestAddress + 8 w + b`, and no byte outside the RAM window.

Why it matters: the Sail run fetches and loads from this map, and the protocol's RAM checks
read the same bytes as the public initial RAM words. -/
theorem baseInitialMemory_get? (base : Spec.BaseAdmitted cfg) (a : ℕ) :
    (initialMemory base).get? a = ramImage base a := by
  rw [Std.ExtHashMap.get?_eq_getElem?]
  unfold initialMemory ramImage
  dsimp only [ramByteAddress, Nat.mul_zero, Nat.add_zero]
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
    · let offset := a - base.lowestAddress.toNat
      let word : Fin (2 ^ base.logKRam) := ⟨offset / 8, inside.2⟩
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

/-- The memory check makes the program's lowest address the layout's lowest address, and puts
it at or above the start of the platform's I/O region.
`crates/binary-jolt-verifier/src/statement.rs::Statement::check_device` -/
private theorem baseCheckedWindow (base : Spec.BaseAdmitted cfg)
    (memory : Spec.checkMemoryBounds base.statement base.logKRam = .ok ()) :
    base.lowestAddress.toNat = base.statement.memoryLayout.lowestAddress ∧
      WholeRun.ioRegion.base.toNat ≤ base.lowestAddress.toNat := by
  have checked : base.lowestAddress.toNat = base.statement.memoryLayout.lowestAddress ∧
      ∃ layout, base.statement.memoryLayout.canonical = .ok layout ∧
        layout.words = base.statement.memoryLayout.words := by
    unfold Spec.checkMemoryBounds at memory
    cases hc : base.statement.memoryLayout.canonical <;>
      simp only [hc, Except.mapError, bind, Except.bind, throw, throwThe,
        MonadExceptOf.throw] at memory
    · cases memory
    split at memory
    · cases memory
    split at memory
    · cases memory
    exact ⟨not_not.mp (by assumption), _, rfl, not_not.mp (by assumption)⟩
  obtain ⟨origin, layout, hc, words⟩ := checked
  have h := canonicalLayout_lowestAddress_ge hc
  simp only [Verifier.Transcript.MemoryLayout.words, List.cons.injEq] at words
  refine ⟨origin, ?_⟩
  rw [origin]
  change 2 ^ 30 ≤ _
  unfold Verifier.Transcript.MemoryLayout.lowestAddress at h ⊢
  rw [words.2.2.1, words.2.2.2.2.2.1] at h
  exact h

/-- The platform setup leaves every architectural register that it does not set at its reset
value. -/
private theorem baseResetLookup (base : Spec.BaseAdmitted cfg) (r : Register)
    (h : ¬Step.Overlaid r ∧ Register.htif_tohost_base ≠ r ∧ Register.misa ≠ r ∧
      Register.pma_regions ≠ r ∧ Register.minstret_increment ≠ r ∧ Register.minstret ≠ r ∧
      Register.PC ≠ r) :
    (Spec.Epoch1.initial base).regs.get? r =
      some (initialRegisterValue base.statement.program.entryPc.toBitVec 0 r) := by
  obtain ⟨ho, h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  simp only [Spec.Epoch1.initial, WholeRun.sailRegs, Step.setReg_get?_ne _ _ h₁,
    Step.setReg_get?_ne _ _ h₂, Step.setReg_get?_ne _ _ h₃, Step.setReg_get?_ne _ _ h₄,
    Step.setReg_get?_ne _ _ h₅, Step.setReg_get?_ne _ _ h₆,
    Step.systemProject_get?_of_not_overlaid _ ho, init_state_register]
  rfl

-- Sail implements x1 through x31 by separate register reads.
/-- Every integer-register read returns zero at the start. -/
private theorem baseResetRegisters (base : Spec.BaseAdmitted cfg) (r : Reg) :
    rX_bits (.Regidx r) (Spec.Epoch1.initial base) = .ok 0 (Spec.Epoch1.initial base) := by
  simp only [rX_bits, rX, regval_from_reg]
  split <;> simp only [bind, EStateM.bind, pure, EStateM.pure]
  · rfl
  all_goals
    rw [readReg_eq_of_get? _ (Spec.Epoch1.initial base) _ (baseResetLookup base _
      (by unfold Step.Overlaid; decide))]
    rfl

/-- The start represents the machine's initial state over the listing, given that the RAM window
starts at or above the base of the platform's I/O region. -/
private theorem baseRepresents (base : Spec.BaseAdmitted cfg) (src : Program)
    (listed : Spec.SourceProgram cfg base src)
    (floor : WholeRun.ioRegion.base.toNat ≤ base.lowestAddress.toNat) :
    Represents src (ramImage base) (ramWindow cfg base)
      (initialState base.pub) (Spec.Epoch1.initial base) := by
  let entry := base.statement.program.entryPc.toBitVec
  let mem := initialMemory base
  let device := initialDevice
  let tape : JoltAdviceTape := ⟨#[], 0⟩
  let jt := init_state entry #[] device tape
  let t := WholeRun.sailRegs jt entry 0 false
  let u := Step.setReg t Register.htif_tohost_base none
  let s : SailState := { u with mem := mem }
  have ht : Step.StepInvariant t :=
    WholeRun.stepInvariant_sailRegs jt (WholeRun.stepInvariant_init_state _ _ _ _) _ _ _
  have hs : Step.StepInvariant s := WholeRun.stepInvariant_withMem
    (ht.setReg Register.htif_tohost_base none (by simp [Step.invariantReg])) _
  refine
    { pc := ?_
      regs := ?_
      ram := ?_
      code := listed.decodes
      intact := fun _ _ _ _ _ _ hv => (baseInitialMemory_get? base _).trans hv
      inv := hs
      misa := ?_
      htif := Std.ExtDHashMap.get?_insert_self
      pma := ?_
      window := floor
      mprv := ?_ }
  · change u.regs.get? Register.PC = _
    simp only [u, t, WholeRun.sailRegs, Step.setReg_get?_ne _ _
      (show Register.htif_tohost_base ≠ Register.PC by decide), Step.setReg_get?_ne _ _
      (show Register.misa ≠ Register.PC by decide), Step.setReg_get?_ne _ _
      (show Register.pma_regions ≠ Register.PC by decide), Step.setReg_get?_ne _ _
      (show Register.minstret_increment ≠ Register.PC by decide), Step.setReg_get?_ne _ _
      (show Register.minstret ≠ Register.PC by decide)]
    change _ = some base.statement.program.entryPc.toBitVec
    exact Std.ExtDHashMap.get?_insert_self
  · intro r hr
    simpa only [State.read, ite_eq_right hr, initialState] using baseResetRegisters base r
  · intro k b hb
    change (initialMemory base).get? (base.lowestAddress.toNat + 8 * k.val + b) =
      some ((base.initialRam k >>> (8 * b)).setWidth 8)
    rw [baseInitialMemory_get?]
    have hk := k.isLt
    simp only [ramImage, ramByteAddress, wordByte, Nat.mul_zero, Nat.add_zero, Nat.add_assoc,
      Nat.add_sub_cancel_left, Nat.le_add_right,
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

/-- **The Sail start and the protection of the code.** Let `src` be the source listing of an
admitted base, and let the memory check pass. Then the Sail start `Spec.Epoch1.initial base`
represents the machine's initial state over `src`, the RAM image and the RAM window. Every RAM
word that holds a byte of a listed instruction is one of the protected words of the base.

Why it matters: these are the start and code premises of the lift from a proved table of the
plain RV64I PIOP to an admissible Sail run. The listing gives each instruction a valid row
below the code extent, and the memory check equates the program's lowest address with the
origin at which the protected intervals are clipped.
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::RamProtection::draw`,
`crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::check_finish` -/
theorem startAndCodeOfBase (base : Spec.BaseAdmitted cfg) (src : Program)
    (listed : Spec.SourceProgram cfg base src)
    (memory : Spec.checkMemoryBounds base.statement base.logKRam = .ok ()) :
    Represents src (ramImage base) (ramWindow cfg base)
      (initialState base.pub) (Spec.Epoch1.initial base) ∧
    ∀ k, CodeWord src (ramWindow cfg base) k → ProtectedWord base.protectedWords k := by
  obtain ⟨origin, floor⟩ := baseCheckedWindow base memory
  refine ⟨baseRepresents base src listed floor, ?_⟩
  rintro word ⟨pc, i, hi, byte, hb, hw⟩
  obtain ⟨k, _, hk, _, stored⟩ := listed.lowers pc i hi
  let program := base.statement.program
  have size : program.rows.flags.size = 2 ^ base.logKBytecode :=
    program.sized.2.2.2.2.2.2.2.2.2
  have he := validRow_lt_extent program.rows k.val (by rw [size]; exact k.isLt) stored.valid
  have aperture : base.pub.PcRangeFits := ⟨program.pcRange.aligned, program.pcRange.fits⟩
  have hfit := aperture.fits
  have hpc : pc.toNat = program.pcBase.toNat + 4 * k.val := by
    rw [← pc_of_rowIndex aperture hk, PublicRows.pc, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rfl
  refine codeByte_protectedWord _ _ _ _ base.protectedOf word (pc.toNat + byte) ?_ ?_ ?_
  · change program.pcBase.toNat ≤ _
    omega
  · change _ < program.pcBase.toNat + 4 * program.rows.extent
    omega
  · rw [← origin]
    exact hw

end BinaryJoltQed.Piop.Stages
