import BinaryJoltQed.Piop.Composition.Defs.Witness
import BinaryJoltQed.Piop.Integer.Proofs.Configured
import BinaryJoltQed.Piop.Router.Slots.Proofs.Configured
import BinaryJoltQed.Machine.Run.Proofs.Statements
import BinaryJoltQed.Protocol.Constraints.Encoding
import BinaryJoltQed.Constraints.Run.Proofs.Selection
import BinaryJoltQed.Constraints.Run.Proofs.ZeroRegister

/-!
# Configured entries of the committed sheets

The selectors must fetch a valid public row before the routing identity can be used.
The record parities then recover the lane residual and the integer result.
-/

namespace BinaryJoltQed.Piop.Composition.MachineProof

open Spec Protocol Verifier.Transcript
open Constraints.Run
open Rv64i (Instr Word StraddleRecord StraddleObligations)
open Bytecode (Configuration BytecodeRow BaseWords SourceParts stores)
open Tables (logKRam logKBytecode PublicRows ofBool)
open Rv64i (rowOf)
open private integerRecord_iff_eval from BinaryJoltQed.Piop.Integer.Proofs.Configured.Trace
open private memory from BinaryJoltQed.Machine.Run.Proofs.Complete

variable {shape : Shape} (inst : Instance shape)

/-- Admission gives the source program and final PC at the selected chunk widths. -/
theorem selectedRows :
    (publicRows inst).final = inst.finalPc.toBitVec ∧
      ValidInstance shape.configuration shape.logT inst.admitted.widths (publicRows inst)
        inst.base.lowestAddress.toBitVec inst.source := by
  obtain ⟨_, _, rows, same, final, valid⟩ := validInstance_of_admission shape inst
  have eq : publicRows inst = rows := eq_of_heq ((cast_heq _ _).trans same.symm)
  rw [eq]
  exact ⟨final, valid⟩

/-- Both occupancy choices use the canonical tensor for the admitted configuration. -/
theorem realizes : RoutesRealize shape.configuration inst.admitted.widths
    (publicRows inst) inst.base.lowestAddress.toBitVec (routes inst) :=
  (Router.Slots.canonical_routes_realize_witness _ _ _ _ inst.admitted.validRegistration.1
    (decide (0 < inst.header.familySlots .load))).2

variable (sheets : Witness shape)

/-- Each family contributes at most one decoded record per allocated slot. -/
theorem straddleBound (fam : Constraints.Run.StraddleFamily) :
    ((inst.decodeStraddle sheets).filter fun r => r.family = fam).length ≤
      inst.header.familySlots (headerFamily fam) := by
  have bound (decode : Spec.StraddleFamily → ℕ → Option StraddleRecord)
      (family : ∀ f n r, decode f n = some r → headerFamily r.family = f) :
      (((Spec.StraddleFamily.all.flatMap fun f =>
        (List.range (inst.header.familySlots f)).filterMap (decode f))).filter
          fun r => r.family = fam).length ≤ inst.header.familySlots (headerFamily fam) := by
    have empty (f : Spec.StraddleFamily) (ne : headerFamily fam ≠ f) :
        ((List.range (inst.header.familySlots f)).filterMap (decode f)).filter
          (fun r => decide (r.family = fam)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro r hr
      obtain ⟨n, _, hit⟩ := List.mem_filterMap.mp hr
      intro h
      exact ne ((congrArg headerFamily (of_decide_eq_true h)).symm.trans (family f n r hit))
    have size (f : Spec.StraddleFamily) :
        (((List.range (inst.header.familySlots f)).filterMap (decode f)).filter
          fun r => decide (r.family = fam)).length ≤ inst.header.familySlots f :=
      List.length_filter_le .. |>.trans ((List.length_filterMap_le ..).trans_eq List.length_range)
    simp only [Spec.StraddleFamily.all, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.filter_append]
    cases hf : headerFamily fam with
    | load => rw [empty .store (by simp [hf]), List.append_nil]; exact size _
    | store => rw [empty .load (by simp [hf]), List.nil_append]; exact size _
  unfold Instance.decodeStraddle
  apply bound
  intro f n r hit
  obtain ⟨pair, found, made⟩ := Option.bind_eq_some_iff.mp hit
  have member := List.mem_of_find?_eq_some found
  have polarity : ∀ p ∈ f.port.pairs,
      headerFamily (if p.kind.isStore then .store else .load) = f := by
    cases f <;> decide
  split at made
  · cases made
    exact polarity pair member
  · contradiction

/-- An odd list of records supplies a pointer to its cycle. -/
theorem recordOfOdd {α : Type} (ptr : α → ℕ) {xs : List α} {j : ℕ}
    (odd : (xs.filter (fun x => ptr x == j)).length % 2 = 1) :
    ∃ x ∈ xs, ptr x = j := by
  have ne : xs.filter (fun x => ptr x == j) ≠ [] := by intro e; simp [e] at odd
  obtain ⟨x, mem⟩ := List.exists_mem_of_ne_nil _ ne
  obtain ⟨inList, points⟩ := List.mem_filter.mp mem
  exact ⟨x, inList, beq_iff_eq.mp points⟩

/-- Membership and parity give the opcode and operands of an advice cycle. -/
theorem adviceRecord (checks : IntegerIdentities inst sheets)
    (j : Fin (2 ^ shape.logT))
    (advice : (Constraints.Run.laneRow shape.configuration (sheets ⟨0, Nat.two_pow_pos _⟩)
      inst.admitted.widths (publicRows inst) j).variant = some .ADVICE) :
    ∃ r ∈ inst.decodeInteger sheets, r.cycle = j.val ∧
      (Constraints.Run.laneRow shape.configuration (sheets ⟨0, Nat.two_pow_pos _⟩)
        inst.admitted.widths (publicRows inst) j).imm.toNat = (Integer.Records.MOpcode.index r.op).val ∧
      ∃ bound, Integer.recordChecks (r.committed.virtualize (sheets ⟨0, Nat.two_pow_pos _⟩)
        inst.admitted.widths (publicRows inst) bound) := by
  have odd := checks.2 j
  rw [advice] at odd
  obtain ⟨r, mem, ptr⟩ := recordOfOdd MRecord.cycle (xs := inst.decodeInteger sheets)
    (j := j.val) odd
  obtain ⟨bound, _, code, ok⟩ := checks.1 r mem
  have time : (⟨r.cycle, bound⟩ : Fin (2 ^ shape.logT)) = j := Fin.ext ptr
  rw [time] at code
  exact ⟨r, mem, ptr, code, bound, ok⟩

/-- The integer equations force the write word at every advice row. -/
private theorem integerEntries (checks : IntegerIdentities inst sheets) :
    IntegerRecordsHold shape.configuration inst.admitted.widths (traceBits (shape := shape) sheets)
      (inst.decodeStraddle sheets) (publicRows inst) := by
  let B := sheets ⟨0, Nat.two_pow_pos _⟩
  let row := Constraints.Run.laneRow shape.configuration B inst.admitted.widths (publicRows inst)
  refine ⟨B, fun _ _ => rfl, fun j => ?_⟩
  have mode : (row j).mode =
      if (row j).variant = some .ADVICE then modeOfCode (row j).imm else none := rfl
  by_cases active : (row j).variant = some .ADVICE
  · obtain ⟨r, _, ptr, code, bound, ok⟩ := adviceRecord inst sheets checks j active
    have hm : (row j).mode = some (.mul r.op) := by
      rw [mode, ite_eq_left active, modeOfCode, code]
      cases r.op with
      | inl op => cases op <;> rfl
      | inr op => cases op <;> rfl
    apply (integerRecord_iff_eval _ _ _ hm).mpr
    have time : (⟨r.cycle, bound⟩ : Fin (2 ^ shape.logT)) = j := Fin.ext ptr
    have result := Integer.mulDivClassEquations_sound _ ok
    simp only [CommittedMRecord.virtualize, MRecord.committed, time] at result
    exact result
  · rw [Rv64i.Configured.IntegerRecord, mode, ite_eq_right active]
    trivial

/-- Parity removes the extra crossing bit before testing the lane relation. -/
theorem residualsIff {T : ℕ} {cfg : Configuration} {w : Layout.ChunkWidths}
    {bits : Fin T → Fin 256 → F128} {rs : List StraddleRecord}
    {pub : PublicRows (logKRam w) (logKBytecode w)} {low : Word} {rt : ConfiguredRoutes cfg}
    (routing : RoutedWitnessIdentity cfg w bits rs pub low rt)
    (checked : StraddleRecordsHold cfg w bits rs pub) :
    (∀ i j, Tables.laneResidual Encoding.theta (routedWitness w bits rs pub rt) i j = 0) ↔
      Constraints.Run.LaneRowsHold cfg w bits rs pub low := by
  obtain ⟨B, embed, columns⟩ := routedWitnessMatches_of_identity F128 _ _ _ _ _ _ _ routing checked
  constructor
  · intro zero
    refine ⟨B, embed, fun j i => ?_⟩
    exact (laneResidual_eq_residual _ _ j (fun c hc => columns c hc j) i).symm.trans (zero i j)
  · rintro ⟨C, other, holds⟩ i j
    cases embedded_unique embed other
    exact (laneResidual_eq_residual _ _ j (fun c hc => columns c hc j) i).trans (holds j i)

section Registers

variable {T : ℕ} {w : Layout.ChunkWidths} {pub : PublicRows (logKRam w) (logKBytecode w)}
  {cfg : Configuration} {low : Word} {rs : List StraddleRecord}
  {B : Fin T → Fin 256 → Bool}

/-- A valid selection ties the register addresses and store bit to a lowered instruction. -/
def Selected (cfg : Configuration) (low : Word) (w : Layout.ChunkWidths)
    (B : Fin T → Fin 256 → Bool) (pub : PublicRows (logKRam w) (logKBytecode w)) : Prop :=
  ∀ j, ∃ k i row, Layout.bytecodeIndex w (B j) = k.val ∧
    Rv64i.Configured.lower cfg low (pub.pc k) i = some row ∧ Constraints.Run.StoresRow cfg pub k row

/-- Fetching stored selectors gives all three register reads and the gated update. -/
private theorem registers (lines : cfg.ZicclsmLines) (hot : Machine.Run.Hot w B)
    (selected : Selected cfg low w B pub)
    (lanes : ∀ j, Lane.Holds (Constraints.Run.laneWitness rs B w pub cfg low j)) :
    let bits := fun j c => (ofBool (B j c) : F128)
    RegisterReads w bits pub ∧ RegisterWrite w bits pub := by
  intro bits
  have reads : RegisterReads w bits pub := by
    rw [registerReads_iff_oneHot]
    intro j
    obtain ⟨k, _, row, addr, _, stored⟩ := selected j
    obtain ⟨_, fetch⟩ := bytecodeRowSelected_bytecodeIndex (R := F128) w B j
      (fun c hc => hot j c (by simp [Layout.constraintChunks, hc]))
    have read (f : Fin (2 ^ logKBytecode w) → F128) :
        Tables.fetch w bits f j = f k := (fetch f).trans (congrArg f (Fin.ext addr))
    refine ⟨⟨_, stored.rs1_lt⟩, ⟨_, stored.rs2_lt⟩, ⟨_, stored.rd_lt⟩, ?_, ?_, ?_⟩ <;> intro u
    · rw [Tables.rs1Ra, read, stored.rs1]
      simp [Fin.ext_iff, ofBool]
    · rw [Tables.rs2Ra, read, stored.rs2]
      simp [Fin.ext_iff, ofBool]
    · rw [Tables.rdWa, read, stored.rd]
      simp [Fin.ext_iff, ofBool]
  refine ⟨reads, fun j => ⟨fun b => ?_, fun hs b => ?_⟩⟩
  · exact regVal_zero_of_lowered lines hot selected lanes b j
  · obtain ⟨_, _, _, _, _, sel, _⟩ := reads j
    simp [Tables.rdPre, sel]
    rw [Tables.regVal_succ]
    simp [sel]

end Registers

/-- A crossing load needs a decoded load record and hence an occupied family. -/
private theorem loadsAdmitted (lines : shape.configuration.ZicclsmLines)
    (records : StraddleRecordsHold shape.configuration inst.admitted.widths
      (traceBits (shape := shape) sheets) (inst.decodeStraddle sheets) (publicRows inst)) :
    CrossingLoadsAdmitted shape.configuration (routes inst).straddleLoad
      (sheets ⟨0, Nat.two_pow_pos _⟩) inst.admitted.widths (publicRows inst) := by
  intro absent j crossing
  obtain ⟨_, B, embed, checked⟩ := records
  cases boolBits_eq_of_embed (b₁ := sheets ⟨0, Nat.two_pow_pos _⟩) embed
  have parity := (checked j).parity
  unfold crossingBit at crossing
  rw [crossing] at parity
  obtain ⟨r, mem, ptr⟩ := recordOfOdd StraddleRecord.cycle
    (xs := inst.decodeStraddle sheets) (j := j.val) parity
  have agree := (checked j).agrees r (List.mem_filter.mpr ⟨mem, beq_iff_eq.mpr ptr⟩)
  have family := Machine.Run.straddleRecord_family_of_agrees lines agree
  by_contra bad
  rw [ite_eq_right bad] at family
  have hit : r ∈ (inst.decodeStraddle sheets).filter (fun x => x.family = .load) :=
    List.mem_filter.mpr ⟨mem, decide_eq_true family⟩
  have live := List.length_pos_of_mem hit
  have pos : 0 < inst.header.familySlots .load := live.trans_le (straddleBound inst sheets .load)
  exact Bool.false_ne_true (absent.symm.trans (decide_eq_true pos))

/-- Assemble the configured entries using the original column openings at the terminal point. -/
theorem equations (mask : shape.configuration.mask = 3)
    (identities : identitiesRelation inst sheets)
    (point : Fin shape.logT → F128) (row : Fin Layout.width → F128)
    (opened : ColumnClaimsCorrect (traceBits (shape := shape) sheets) point row) :
    Constraints.Run.ConstraintEquations shape.configuration inst.admitted.widths
      (traceBits (shape := shape) sheets) (inst.decodeStraddle sheets) (publicRows inst)
      inst.base.lowestAddress.toBitVec (routes inst) inst.statement.panic point row := by
  obtain ⟨zero, chunks, integer, records, entry, outputs, _, final⟩ := identities
  let B := sheets ⟨0, Nat.two_pow_pos _⟩
  let w := inst.admitted.widths
  have hot : Machine.Run.Hot w B := hot_of_embed B w (fun _ _ => rfl) chunks
  have valid := (selectedRows inst).2
  have selected : Selected shape.configuration inst.base.lowestAddress.toBitVec w B
      (publicRows inst) := by
    intro j
    obtain ⟨bound, read⟩ := bytecodeRowSelected_bytecodeIndex (R := F128) w B j
      (fun c hc => hot j c (by simp [Layout.constraintChunks, hc]))
    have hv := validSelection valid.encoded B (inst.decodeStraddle sheets) (routes inst)
      j ⟨_, bound⟩ read (zero 1 j)
    obtain ⟨i, bc, _, lower, stored⟩ := valid.lists _ hv
    exact ⟨_, i, bc, rfl, lower, stored⟩
  have lines := lines_of_three mask
  have routing := realizes inst F128 _ B (inst.decodeStraddle sheets) hot
    (fun j => by obtain ⟨k, _, bc, addr, _, stored⟩ := selected j; exact ⟨k, bc, addr, stored⟩)
    (loadsAdmitted inst sheets lines records)
  have lanes := (residualsIff routing records).mp zero
  obtain ⟨C, embed, holds⟩ := lanes
  cases boolBits_eq_of_embed (b₁ := B) embed
  obtain ⟨reads, writes⟩ := registers lines hot selected holds
  refine ⟨⟨B, fun _ _ => rfl, holds⟩, routing, integerEntries inst sheets integer, records,
    positionSelected_of_oneHot B ?_, ?_, reads, writes, memory F128 hot,
    pcSuccessor_holds _ _ _, opened, outputs, initialMemory_holds _ _ _, entry, final, chunks, ?_, ?_⟩
  · intro j d
    exact hot j (Layout.posChunkStart d, 3) (by fin_cases d <;> simp [Layout.constraintChunks])
  · intro j
    obtain ⟨_, read⟩ := bytecodeRowSelected_bytecodeIndex (R := F128) w B j
      (fun c hc => hot j c (by simp [Layout.constraintChunks, hc]))
    exact ⟨_, read⟩
  · intro j
    obtain ⟨_, sel⟩ := ramWordSelected_ramIndex (R := F128) w B j
      (fun c hc => hot j c (by simp [Layout.constraintChunks, hc]))
    exact ⟨_, sel⟩
  · intro j c
    unfold traceBits
    cases sheets ⟨0, Nat.two_pow_pos _⟩ j c <;> simp [ofBool]

end BinaryJoltQed.Piop.Composition.MachineProof
