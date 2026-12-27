import BinaryJoltQed.Constraints.Run.Proofs.Statements
import BinaryJoltQed.Constraints.Run.Statements.Epoch1
import BinaryJoltQed.Piop.Ports.Proofs.Run.Reconstruct
import BinaryJoltQed.Piop.Ports.Proofs.Run.Tables

/-!
# Reconstruction and permutation of epoch-1 crossing rows

Reconstruction recovers the committed parts of honest records. Permuting the rows
preserves the RAM writes, the per-cycle obligations and both family counts.
-/

namespace BinaryJoltQed.Constraints.Run.Epoch1

open BinaryJoltQed.Rv64i
open BinaryJoltQed.Rv64i.StraddleRecord (recordsAt)
open BinaryJoltQed.Protocol.Layout (ChunkWidths)
open BinaryJoltQed.Protocol.Tables (PublicRows logKRam logKBytecode)

/-- The honest rows rebuild the committed parts of their records. -/
theorem honest_rows_reconstruct : HonestRowsReconstruct := by
  intro T boolBits widths pub straddle rows agree
  have rebuilt : ∀ record ∈ straddle, reconstruct boolBits widths pub rows
      (record.pair, Piop.Straddle.project (recordFamily record) record) =
        some record.committed := fun record mem =>
    reconstruct_project boolBits widths pub rows (recordFamily record) record
      (agree record mem).1 (agree record mem).2.1 (agree record mem).2.2
  refine ⟨fun row mem => ?_, fun row mem store found hfound => ?_, ?_⟩
  · obtain ⟨record, _, rfl⟩ := List.mem_map.mp mem
    exact record.straddling
  · obtain ⟨record, mem', rfl⟩ := List.mem_map.mp mem
    rw [rebuilt record mem'] at hfound
    cases hfound
    change record.kind.isStore = true at store
    simp [recordFamily, Piop.Straddle.project, StraddleRecord.committed, store]
  · have go : ∀ part : List StraddleRecord, (∀ record ∈ part, reconstruct boolBits widths pub
        rows (record.pair, Piop.Straddle.project (recordFamily record) record) =
          some record.committed) →
        (part.map fun record => (record.pair, Piop.Straddle.project (recordFamily record)
          record)).filterMap (reconstruct boolBits widths pub rows) =
          part.map StraddleRecord.committed := by
      intro part found
      induction part with
      | nil => rfl
      | cons record part ih =>
        simp only [List.map_cons]
        rw [List.filterMap_cons_some (found record (by simp)),
          ih fun other mem => found other (by simp [mem])]
    exact go straddle rebuilt

/-- The epoch-1 entries are the epoch-5 entries of the rebuilt records. -/
theorem constraintEquations_iff_reconstructed : ConstraintEquationsIffReconstructed := by
  intro F _ _ cfg logT widths bits B rows pub low routes panic r claimed embed straddling bound
    deltas
  have lanes := laneRowsHold_iff B widths pub rows straddling deltas cfg bits low
  have routed := routedWitnessIdentity_iff B cfg widths bits rows pub low routes straddling deltas
  have integer := integerRecordsHold_iff B widths pub rows straddling deltas cfg bits
  have ram := ramAccess_iff B widths pub rows straddling deltas bits
  have outputs := outputsAgree_iff B widths pub rows straddling deltas bits
  have state := tableState_eq_of_deltasMatch B widths pub rows straddling deltas B
  have base := laneBase_eq_of_deltasMatch B widths pub rows straddling deltas B
  constructor
  · intro h
    refine ⟨lanes.mp h.laneRows, routed.mp h.routedWitness, integer.mp h.integerRecords, ?_,
      h.position, h.bytecodeRow, h.registerReads, h.registerWrite, ram.mp h.ramAccess,
      h.pcSuccessor, h.columnClaims, outputs.mp h.outputs, h.initialMemory, h.entryPc,
      h.finalRow, h.chunksOneHot, h.ramWord, h.commitment⟩
    obtain ⟨_, _, C, e, _, checked⟩ := h.straddleRecords
    cases embedded_unique embed e
    refine ⟨?_, B, embed, ?_⟩
    · intro record mem
      obtain ⟨row, hr, found⟩ := List.mem_filterMap.mp mem
      rw [reconstruct, dite_eq_left (straddling row hr)] at found
      cases found
      exact bound row hr
    · simpa only [state, base] using checked
  · intro h
    refine ⟨lanes.mpr h.laneRows, routed.mpr h.routedWitness, integer.mpr h.integerRecords, ?_,
      h.position, h.bytecodeRow, h.registerReads, h.registerWrite, ram.mpr h.ramAccess,
      h.pcSuccessor, h.columnClaims, outputs.mpr h.outputs, h.initialMemory, h.entryPc,
      h.finalRow, h.chunksOneHot, h.ramWord, h.commitment⟩
    obtain ⟨_, C, e, checked⟩ := h.straddleRecords
    cases embedded_unique embed e
    refine ⟨straddling, bound, B, embed, deltas, ?_⟩
    rwa [state, base]

open BinaryJoltQed.Piop.Ports.Epoch1 (CommittedRecord portWrite cycleWrite)

section Permutation

variable {rows rows' : List CrossingRow} (perm : rows.Perm rows')

include perm

private theorem portWrite_perm :
    portWrite (rows.map crossingPort) = portWrite (rows'.map crossingPort) := by
  funext cycle k
  unfold portWrite
  suffices ∀ {xs ys : List CommittedRecord}, xs.Perm ys → ∀ acc : Word,
      xs.foldl (fun sum r => sum ^^^ r.writeAt k) acc =
        ys.foldl (fun sum r => sum ^^^ r.writeAt k) acc from
    this ((perm.map crossingPort).filter _) 0
  intro xs ys order acc
  induction order generalizing acc with
  | nil => rfl
  | cons _ _ ih => exact ih _
  | swap a b _ =>
    simp only [List.foldl_cons, BitVec.xor_assoc, BitVec.xor_comm (a.writeAt k) (b.writeAt k)]
  | trans _ _ ih₁ ih₂ => exact (ih₁ acc).trans (ih₂ acc)

private theorem increment_perm {R : Type*} [CommRing R] {T : ℕ} (widths : ChunkWidths) :
    recordIncrement (R := R) (T := T) widths rows = recordIncrement widths rows' := by
  funext k i j
  unfold recordIncrement
  exact ((perm.filter _).map _).sum_eq

private theorem reconstruct_perm {T : ℕ} (B : Fin T → Fin 256 → Bool) (widths : ChunkWidths)
    (pub : PublicRows (logKRam widths) (logKBytecode widths)) :
    reconstruct B widths pub rows = reconstruct B widths pub rows' := by
  have writes : scanWrite B widths rows pub = scanWrite B widths rows' pub := by
    funext cycle k
    simp only [scanWrite, cycleWrite, portWrite_perm perm]
  funext row
  simp only [reconstruct, scanWord, writes]

private theorem obligations_perm {T K : ℕ} (B : Fin T → Fin 256 → Bool) (widths : ChunkWidths)
    (pub : PublicRows (logKRam widths) (logKBytecode widths))
    (cfg : Bytecode.Configuration) (s : State K) (row : Bytecode.BytecodeRow)
    (base : Bytecode.BaseWords) (parts : Bytecode.SourceParts) (cycle : ℕ) :
    StraddleObligations cfg s row base parts (records B widths pub rows) cycle ↔
      StraddleObligations cfg s row base parts (records B widths pub rows') cycle := by
  have order : (records B widths pub rows).Perm (records B widths pub rows') := by
    unfold records
    rw [reconstruct_perm perm]
    exact perm.filterMap _
  have atCycle : (recordsAt (records B widths pub rows) cycle).Perm
      (recordsAt (records B widths pub rows') cycle) := order.filter _
  constructor
  · intro h
    exact ⟨by rw [← atCycle.length_eq, h.parity], fun r hr => h.agrees r (atCycle.mem_iff.mpr hr)⟩
  · intro h
    exact ⟨by rw [atCycle.length_eq, h.parity], fun r hr => h.agrees r (atCycle.mem_iff.mp hr)⟩

end Permutation

/-- The epoch-1 entries, the extractor and the protection entry read the rows up to order. -/
theorem constraintEquations_of_perm : ConstraintEquationsOfPerm := by
  intro F _ _ _ cfg logT widths bits rows rows' pub low routes panic perm
  have count : ∀ (store : Bool) (j : Fin (2 ^ logT)),
      familyCount (R := F) rows store j = familyCount rows' store j := by
    intro store j
    unfold familyCount
    exact congrArg Nat.cast (perm.filter _).length_eq
  have src : source widths bits rows pub cfg.zicclsm routes.straddleLoad =
      source widths bits rows' pub cfg.zicclsm routes.straddleLoad := by
    funext router i j
    cases router <;> simp only [source, count, ramRead, ramVal, increment_perm perm]
  refine ⟨fun r claimed => ?_, ?_, fun ws => ?_⟩
  · constructor <;> (
      intro h
      refine ⟨?_, ?_, ?_, ?_, h.position, h.bytecodeRow, h.registerReads, h.registerWrite, ?_,
        h.pcSuccessor, h.columnClaims, ?_, h.initialMemory, h.entryPc, h.finalRow, h.chunksOneHot,
        h.ramWord, h.commitment⟩
      · simpa only [LaneRowsHold, laneWitness, laneBase, ramRead, ramVal, increment_perm perm]
          using h.laneRows
      · simpa only [RoutedWitnessIdentity, routedWitness, src, crossingCorrection, count,
          laneWitness, laneBase, ramRead, ramVal, increment_perm perm] using h.routedWitness
      · simpa only [IntegerRecordsHold, laneBase, ramRead, ramVal, increment_perm perm]
          using h.integerRecords
      · simpa only [StraddleRecordsHold, RowsStraddle, DeltasMatch, perm.mem_iff,
          reconstruct_perm perm, obligations_perm perm, tableState, laneBase, ramRead, ramVal,
          increment_perm perm] using h.straddleRecords
      · simpa only [RamAccess, ramRead, ramVal, increment_perm perm] using h.ramAccess
      · simpa only [OutputsAgree, ramFinal, increment_perm perm] using h.outputs)
  · have states : stateAt (Run.boolOf bits) widths pub rows cfg =
        stateAt (Run.boolOf bits) widths pub rows' cfg := by
      funext n
      induction n with
      | zero => rfl
      | succ n ih =>
        simp only [stateAt, cycleState, stepWithRecords, recordDelta, portWrite_perm perm, ih]
    exact funext fun j => congrFun states j.val
  · simp only [ProtectionHolds, increment_perm perm]

end BinaryJoltQed.Constraints.Run.Epoch1
