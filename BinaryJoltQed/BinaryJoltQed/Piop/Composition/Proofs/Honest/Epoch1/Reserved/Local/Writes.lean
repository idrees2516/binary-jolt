import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Slots
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.MachineTail
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.RamExit

/-!
# Store increments and native read openings

Only the store family contributes to the port write table. Its sum agrees
bit for bit with the update table of the machine. The strict prefixes and
the final sum thus use the same writes, including the last cycle.
-/

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalWrites

open Interactive Verifier Verifier.Transcript Protocol Router.Cycles Integer.Bridge
open CrossingRegistration CrossingRegistration.IntegerHost
open CoveredCycles
open Reduce.Cycles (TableView)
open Memory.Read (ConfiguredInputHolds PortReadsDisjoint FoldedReadsHold twoPartValue)
open private read_residuals from BinaryJoltQed.Piop.Composition.Proofs.Honest.ReadInput
open private low_bits from BinaryJoltQed.Piop.Composition.Proofs.Interfaces
open private MachineTail.table_value from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.MachineTail
open private placed_trace from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Slots
open Memory.Read.Epoch1
open Ports.Epoch1 (portWrite CommittedRecord)
open Constraints.Run.Epoch1 (crossingPort)
open private CrossingRegistration.ignore_loads CrossingRegistration.writer_list from BinaryJoltQed.Piop.Composition.Proofs.Reduction.RamExit
open private Reduce.Ports.Epoch1.live_length from
  BinaryJoltQed.Piop.Reduce.Ports.Proofs.Epoch1.Memory
open private Memory.Read.Epoch1.charP_of_two from
  BinaryJoltQed.Piop.Memory.Read.Proofs.Epoch1.Records

/-- The writer list contains exactly the live store records. -/
private theorem increments {a : Admitted} {o : ConfiguredOracles a} {host : JoinHost a o}
    {view : TableView a o.bundle} {p : Placement view} (source : CycleSource host p)
    (d : o.bundle.Data) (s : MemorySources o.bundle) (same : s.records = source.records) :
    ∀ k i j, Memory.Read.portWrites (readConfig source.native)
      (readHooks (geometry := portGeometry p.frame) source.native s) d k i j =
      Constraints.Run.Epoch1.recordIncrement (R := F128) a.widths (Placed.rows p d) k i j := by
  let g := portGeometry p.frame
  have writers : allWrites (fun (_ : Fin (Memory.Read.writerCount (readPlan g).toPortPlan))
      data => s.records .store data) d = source.records .store d := by
    rw [same, allWrites]
    apply CrossingRegistration.writer_list g (source.records .store d)
    intro absent
    have noRanks : p.frame.ranks .store = 0 := by
      simpa [g, portGeometry] using absent
    have empty := p.frame.census_live_le_ranks .store
    rw [noRanks] at empty
    apply List.eq_nil_of_length_eq_zero
    rw [source.records_eq d, Reduce.Ports.Epoch1.live_length]
    exact Nat.eq_zero_of_le_zero empty
  have writes (l w : ℕ) :
      portWrite ((Placed.rows p d).map crossingPort) l w =
        portWrite (source.records .store d) l w := by
    rw [Placed.rows, List.map_append]
    refine CrossingRegistration.ignore_loads _ _ _ _ ?_
    intro r hr
    obtain ⟨row, hm, rfl⟩ := List.mem_map.mp hr
    obtain ⟨rank, _, found⟩ := List.mem_filterMap.mp hm
    obtain ⟨⟨flag, _⟩, _, rfl⟩ := Option.map_eq_some_iff.mp found
    have loads : ∀ pair ∈ Straddle.Family.load.pairs, pair.kind.isStore = false := by decide
    rw [crossingPort, CommittedRecord.writeAt_ofCrossing]
    simp [loads (Straddle.Family.load.pair flag) (List.get_mem _ _)]
  have : CharP F128 2 := Memory.Read.Epoch1.charP_of_two CharTwo.add_self_eq_zero
  have inc (k : Fin (2 ^ a.logKRam)) (i : Fin 64) (j : Fin (2 ^ a.logT)) :
      Memory.Read.portWrites (readConfig source.native) (readHooks (geometry := g) source.native s)
        d k i j = Constraints.Run.Epoch1.recordIncrement (R := F128) a.widths (Placed.rows p d) k i j := by
    refine (portWrites_recordHooks (config := readConfig source.native) (oracle := o.bundle)
      CharTwo.add_self_eq_zero (readPlan g) (fun l data => s.reads (readerFamily g l) data)
      (fun _ data => s.records .store data) d k i j).trans ?_
    rw [writers, Constraints.Run.Epoch1.recordIncrement_eq, Constraints.Run.Epoch1.recordDelta, writes]
    rfl
  exact inc

variable {B : OracleBundle} {b : BridgeView B} {p : Placement (committedTable b)}
    (front : IntegerLayout p) (fit : BridgeShape p) (π : ℕ → ℕ)
    (ρ : UnreservedVerifier.Route) (cov : Coverage b) (xs : Selections p.frame)

/-- The four register and RAM cells are evaluations at the slot prefix and cycle point. -/
private theorem values (d : B.Data) :
    let h := (joined front fit π ρ cov xs).toJoinHost
    let source := (integer front fit π ρ cov xs).checked
    ∀ y : CycleResult h source.links p,
    y.after.output.nativeOpening =
      h.native.batch.openingAt y.after.output.linked y.after.output.point d →
    let r := (y.reads b.bytecode).toInput
    let bits := fieldTable (Placed.trace p d)
    let pub := b.bytecode.pub
    r.rs1Value = twoPartValue r.p r.r₃ (Tables.rs1 b.admitted.widths bits pub) ∧
    r.rs2Value = twoPartValue r.p r.r₃ (Tables.rs2 b.admitted.widths bits pub) ∧
    r.rdPreValue = twoPartValue r.p r.r₃ (Tables.rdPre b.admitted.widths bits pub) ∧
    r.ramReadValue = twoPartValue r.p r.r₃
      (Constraints.Run.Epoch1.ramRead b.admitted.widths bits (Placed.rows p d) pub) := by
  intro h source y honest r bits pub
  have point : r.p = EvalContext.slice (source.slotPoint y) 0 6 := low_bits (source.slotPoint y)
  have cell (t : Fin 64 → Fin (2 ^ b.logT) → F128) :
      twoPartValue r.p r.r₃ t =
        tableAt b.admitted t (EvalContext.slice (source.slotPoint y) 0 6) r.r₃ := by
    rw [point]
    exact MachineTail.table_value b.admitted _ _ t
  have same := congrArg (fun v => (h.values v).base) honest
  change (h.cells y.after.output).base = _ at same
  dsimp only [bits]
  rw [placed_trace p d]
  refine ⟨Eq.trans ?_ (cell (Tables.rs1 b.admitted.widths (fieldTable (b.trace d)) pub)).symm,
    Eq.trans ?_ (cell (Tables.rs2 b.admitted.widths (fieldTable (b.trace d)) pub)).symm,
    Eq.trans ?_ (cell (Tables.rdPre b.admitted.widths (fieldTable (b.trace d)) pub)).symm,
    Eq.trans ?_ (cell (Constraints.Run.Epoch1.ramRead b.admitted.widths
      (fieldTable (b.trace d)) (Placed.rows p d) pub)).symm⟩
  · exact congrArg (fun v => v.rs1) same
  · exact congrArg (fun v => v.rs2) same
  · exact congrArg (fun v => v.rdPre) same
  · exact congrArg (fun v => v.ramRead) same

/-- The replay discharges the read checks once the crossing target and the
absence of a native increment on crossing reads have been established. -/
private theorem read_input (d : B.Data)
    (keep : Constraints.Run.Epoch1.ProtectionHolds b.admitted.widths (fieldTable (Placed.trace p d))
      (Placed.rows p d) b.bytecode.pub b.admitted.protectedWords)
    (out : Constraints.Run.Epoch1.OutputsAgree b.admitted.widths (fieldTable (Placed.trace p d))
      (Placed.rows p d) b.bytecode.pub) :
    let h := (joined front fit π ρ cov xs).toJoinHost
    let source := (integer front fit π ρ cov xs).checked
    ∀ y : CycleResult h source.links p,
    let g := portGeometry p.frame
    let s := (Crossings.fromRouter y.after).sources source.records
    let hooks := readHooks (geometry := g) source.native s
    let c := readConfig source.native
    let r := (y.reads source.native).toInput
    let target := fun _ : Fin (Memory.Read.memoryReads (readPlan g).toPortPlan) =>
      (slotTarget g y.fields).getD 0
    y.after.output.nativeOpening =
      h.native.batch.openingAt y.after.output.linked y.after.output.point d →
    PortReadsDisjoint c hooks (source.trace d) d →
    FoldedReadsHold c hooks (source.trace d) d r.p target →
    ConfiguredInputHolds c source.trace hooks r target d := by
  intro h source y g s hooks c r target honest separate folded
  have inc : ∀ k i j, Memory.Read.portWrites c hooks d k i j =
      Constraints.Run.Epoch1.recordIncrement (R := F128) b.admitted.widths (Placed.rows p d)
        k i j := increments source d s rfl
  have stable : ∀ k z j, Tables.protectedMask c.protectedWords k *
      Memory.Read.portWrites c hooks d k z j = 0 := by
    intro k z j
    rw [inc]
    exact keep.2 k z j
  have outputs : Memory.Read.ConfiguredOutputsAgree c hooks (source.trace d) d := by
    intro k z
    have last : Memory.Read.portRamFinal c hooks (source.trace d) d k z =
        Constraints.Run.Epoch1.ramFinal b.admitted.widths (fieldTable (Placed.trace p d))
          (Placed.rows p d) b.bytecode.pub k z := by
      unfold Memory.Read.portRamFinal Constraints.Run.Epoch1.ramFinal
      exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => inc k z j)
    rw [last]
    exact out k z
  have ram : Memory.Read.portRamRead c hooks (source.trace d) d =
      Constraints.Run.Epoch1.ramRead b.admitted.widths (fieldTable (Placed.trace p d))
        (Placed.rows p d) b.bytecode.pub := by
    funext z j
    unfold Memory.Read.portRamRead Constraints.Run.Epoch1.ramRead
    refine Finset.sum_congr rfl fun k _ => congrArg (_ * ·) ?_
    unfold Memory.Read.portRamVal Constraints.Run.Epoch1.ramVal
    refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun l _ => ?_)
    exact congrArg₂ (· * ·) rfl (inc k z l)
  obtain ⟨rs1, rs2, rd, old⟩ := values front fit π ρ cov xs d y honest
  have zeros := read_residuals c hooks (source.trace d) d r.p r.r₃ keep.1 stable outputs
  exact ⟨⟨rs1, rs2, rd, by rw [ram]; exact old, separate, folded⟩, zeros.1, zeros.2⟩

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalWrites
