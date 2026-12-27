import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.ProjectedRead
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.ActiveWeights
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.CoveredCycles

/-!
# Recovering the reserved cycle fields from memory

The memory reads give the register values and the RAM word with earlier
store increments. The canonical claims and the added columns determine the
remaining native fields. The link counts use the masked ranks at the same
cycle point. These projections work independently of the Advice field.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.MemberFields

open Interactive Verifier Verifier.Transcript Protocol EvalContext Router.Cycles Integer.Bridge
open CrossingRegistration
open Reduce.Cycles (TableView CanonicalClaimsHold sheetZero pointOf AddedColumnClaim)
open Reduce.Ports (StraddleFamily occupiedFamilies)
open Reduce.Ports.Epoch1 (Draws kinds placedRows parameters linkCount_eq)
open Constraints.Run.Epoch1 (familyCount)
open BinaryJoltQed.Records.PublicTiles (cubeWeight)
open private low_bits from
  BinaryJoltQed.Piop.Composition.Proofs.Interfaces
open private increment_columns from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Columns
open private CrossingRegistration.cycle_value CrossingRegistration.cast_shared from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.OccupiedWeights
open private Native.tagged_count Native.interpolate_count Native.cast_counts from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.PlacedCount

variable {a : Admitted} {o : ConfiguredOracles a} {host : JoinHost a o}
    {view : TableView a o.bundle} {p : Placement view} (src : CycleSource host p)

section History

open Memory.Read.Epoch1
open Ports.Epoch1 (portWrite CommittedRecord)
open Constraints.Run.Epoch1 (crossingPort)
open private CrossingRegistration.ignore_loads CrossingRegistration.writer_list from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.RamExit
open private Reduce.Ports.Epoch1.live_length from
  BinaryJoltQed.Piop.Reduce.Ports.Proofs.Epoch1.Memory
open private Memory.Read.Epoch1.charP_of_two from
  BinaryJoltQed.Piop.Memory.Read.Proofs.Epoch1.Records

/-- The placed store writes give exactly the record increments of the native RAM table. -/
private theorem ram_history (d : o.bundle.Data)
    (s : MemorySources o.bundle) (same : s.records = src.records) :
    Memory.Read.portRamRead (readConfig src.native)
      (readHooks (geometry := portGeometry p.frame) src.native s) (src.trace d) d =
    Constraints.Run.Epoch1.ramRead a.widths (fieldTable (src.trace d)) (src.rows d)
      src.native.pub := by
  let g := portGeometry p.frame
  have writers : allWrites (fun (_ : Fin (Memory.Read.writerCount (readPlan g).toPortPlan))
      data => s.records .store data) d = src.records .store d := by
    rw [same, allWrites]
    apply CrossingRegistration.writer_list g (src.records .store d)
    intro absent
    have noRanks : p.frame.ranks .store = 0 := by
      simpa [g, portGeometry] using absent
    have empty := p.frame.census_live_le_ranks .store
    rw [noRanks] at empty
    apply List.eq_nil_of_length_eq_zero
    rw [src.records_eq d, Reduce.Ports.Epoch1.live_length]
    exact Nat.eq_zero_of_le_zero empty
  have writes (l w : ℕ) :
      portWrite ((src.rows d).map crossingPort) l w =
        portWrite (src.records .store d) l w := by
    rw [CycleSource.rows, List.map_append]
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
      Memory.Read.portWrites (readConfig src.native) (readHooks (geometry := g) src.native s)
        d k i j = Constraints.Run.Epoch1.recordIncrement (R := F128) a.widths (src.rows d) k i j := by
    refine (portWrites_recordHooks (config := readConfig src.native) (oracle := o.bundle)
      CharTwo.add_self_eq_zero (readPlan g) (fun l data => s.reads (readerFamily g l) data)
      (fun _ data => s.records .store data) d k i j).trans ?_
    rw [writers, Constraints.Run.Epoch1.recordIncrement_eq, Constraints.Run.Epoch1.recordDelta, writes]
    rfl
  funext i j
  unfold Memory.Read.portRamRead Constraints.Run.Epoch1.ramRead
  refine Finset.sum_congr rfl fun k _ => congrArg (_ * ·) ?_
  unfold Memory.Read.portRamVal Constraints.Run.Epoch1.ramVal
  refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun l _ => ?_)
  exact congrArg₂ (· * ·) rfl (inc k i l)

end History

variable (y : CycleResult host src.links p) (d : o.bundle.Data)
    (m : MemoryClaims (geometry := portGeometry p.frame) src.native view
      ((Crossings.fromRouter y.after).sources src.records))

/-- Read, bytecode and canonical claims determine the base fields, including the old RAM word.
The reconstruction uses the canonical claims (`canonical`) in addition to the read and bytecode
claims. -/
theorem base_opening
    (read : ProjectedRead.Reads (readConfig src.native) o.bundle src.trace
      (readHooks (geometry := portGeometry p.frame) src.native
        ((Crossings.fromRouter y.after).sources src.records))
      d (y.reads src.native).toInput
      (fun _ => (slotTarget (portGeometry p.frame) y.fields).getD 0))
    (bc : Memory.Bytecode.ConfiguredClaimsHold a src.native (bytecodeOccupancy p.frame)
      (src.bytecode y m) (src.trace d))
    (output : Memory.Bytecode.ConfiguredOutput a src.native (bytecodeOccupancy p.frame))
    (canonical : CanonicalClaimsHold (src.nativeInput y m output)
      (fieldTable (src.trace d))) :
    let out := (keyBatch host src.links).joinOutput y.result
    let r := host.cyclePoint out
    let slot := host.native.batch.outputSlotPoint (host.nativeOut out)
    let ram := Constraints.Run.Epoch1.ramRead a.widths (fieldTable (src.trace d)) (src.rows d)
      src.native.pub
    (host.cells out).base = { nativeValues src.native [] slot r (src.trace d) with
      ramRead := tableAt a ram (slice slot 0 6) r } := by
  dsimp only
  rw [← y.same]
  have unpack {n : ℕ} (x : Fin n → F128) : pointOf (Vector.ofFn x) = x := by
    funext i
    simp [pointOf]
  unfold CanonicalClaimsHold at canonical
  simp only [CycleSource.nativeInput, unpack] at canonical
  have point : (y.reads src.native).toInput.p = slice (src.slotPoint y) 0 6 :=
    low_bits (src.slotPoint y)
  have h₁ := read.rs1
  have h₂ := read.rs2
  have h₃ := read.rdPre
  have h₄ := read.ramRead
  rw [point] at h₁ h₂ h₃ h₄
  rw [ram_history src d ((Crossings.fromRouter y.after).sources src.records) rfl] at h₄
  apply (Verifier.Stages.Router.Cycles.Values.mk.injEq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
  refine ⟨h₁.trans (CrossingRegistration.cycle_value (a := a) _ _ _),
    h₂.trans (CrossingRegistration.cycle_value (a := a) _ _ _),
    h₃.trans (CrossingRegistration.cycle_value (a := a) _ _ _), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    h₄.trans (CrossingRegistration.cycle_value (a := a) _ _ _),
    ?_, ?_, ?_, canonical.2.2.2.2.2.2.1⟩
  · exact congrArg (fun c => c.imm) bc.1
  · exact congrArg (fun c => c.fallThroughPC) bc.1
  · exact congrArg (fun c => c.pcPlusImm) bc.1
  · exact congrArg (fun c => c.pc) bc.1
  · exact congrArg (fun c => c.nextPC) bc.1
  · exact canonical.2.2.2.1.trans (CrossingRegistration.cycle_value (a := a) _ _ _)
  · exact congrArg (fun c => c.variant) bc.1
  · exact congrArg (fun c => c.shiftKind) bc.1
  · exact canonical.2.2.2.2.1.trans (CrossingRegistration.cycle_value (a := a) _ _ _)
  · exact canonical.2.2.2.2.2.1.trans (CrossingRegistration.cycle_value (a := a) _ _ _)
  · exact congrArg (fun c => c.accessKind) bc.1
  · exact congrArg (fun c => c.keyKind) bc.1
  · exact congrArg (fun c => c.branch) bc.1

/-- The two added columns authenticate the load increment and shared address. -/
private theorem shared_columns
    (bc : Memory.Bytecode.ConfiguredClaimsHold a src.native (bytecodeOccupancy p.frame)
      (src.bytecode y m) (src.trace d))
    (rows : (fun j => sheetZero (view.traceRow d j)) = fieldTable (src.trace d))
    (bridge : p.frame.placement.integer.isSome = true → Option (AddedColumnClaim 256))
    (added : PacketClaims.Added view (src.addedColumns y bridge) d
      (host.cyclePoint y.after.output)) :
    let r := host.cyclePoint y.after.output
    let x := slice (host.native.batch.outputSlotPoint (host.nativeOut y.after.output)) 0 6
    let bits := fieldTable (src.trace d)
    (∀ h, (src.keyOpenings y).values.increment h =
      Router.Cycles.tableAt a (Tables.incTable bits) x r) ∧
    (∀ h, ((src.keyOpenings y).cells.cells h).code =
      Straddle.tableValue (Tables.fetch a.widths bits (Memory.Bytecode.straddleRowTable src.native)) r) ∧
    (∀ h, ((src.keyOpenings y).cells.cells h).address =
      Straddle.tableValue (fun j => addressValue a.widths x (src.trace d j)) r) := by
  intro r x bits
  have columns (c) (mem : c ∈ src.addedColumns y bridge) :
      c.value = ∑ j, Protocol.eq r (Protocol.bits j) * ∑ i, c.columnWeight i * bits j i := by
    unfold bits
    rw [← rows]
    exact added c mem
  refine ⟨?_, ?_, ?_⟩
  · intro h
    refine (columns ⟨(BridgeRead.weight x · .increment),
      (src.keyOpenings y).values.increment h⟩ ?_).trans ?_
    · apply List.mem_append_left
      apply List.mem_append_left
      rw [dite_eq_left (show (portGeometry p.frame).occupied .load = true from h)]
      exact List.mem_cons_self
    · refine Finset.sum_congr rfl fun j _ => congrArg (_ * ·) ?_
      exact (increment_columns bits j x).symm
  · intro h
    rw [Straddle.tableValue, Router.Cycles.eval_table_eq_mleAt]
    exact (src.bytecode_kind y m h).symm.trans (bc.2.2 h)
  · intro h
    rw [Straddle.tableValue, Router.Cycles.eval_table_eq_mleAt]
    refine (columns ⟨(fun i => addressValue p.frame.widths x (fun b => b == i)),
      ((src.keyOpenings y).cells.cells h).address⟩ ?_).trans ?_
    · apply List.mem_append_right
      rw [dite_eq_left (show (bytecodeOccupancy p.frame).straddle = true from h)]
      exact List.mem_cons_self
    · rw [p.widths]
      refine Finset.sum_congr rfl fun j _ => congrArg (_ * ·) ?_
      exact (address_linear a.widths x (src.trace d j)).symm

/-- Key openings evaluate the same code and address at the native points. -/
private theorem shared_tables (out : host.Output) :
    let r := host.cyclePoint out
    let x := slice (host.native.batch.outputSlotPoint (host.nativeOut out)) 0 6
    let bits := fieldTable (src.trace d)
    (src.links.openingAt out.linked out.point d).cells = fun _ =>
      ⟨Straddle.tableValue (Tables.fetch a.widths bits (Memory.Bytecode.straddleRowTable src.native)) r,
        Straddle.tableValue (fun j => addressValue a.widths x (src.trace d j)) r⟩ := by
  intro r x bits
  unfold x
  rw [(src.output_points out).1]
  let x := slice (host.native.view out.linked.statement).slotPoint 0 6
  have code : src.links.shared out.linked d .code =
      Tables.fetch a.widths bits (Memory.Bytecode.straddleRowTable src.native) := by
    funext j
    rfl
  have address : src.links.shared out.linked d .address =
      fun j => addressValue a.widths x (src.trace d j) := by
    funext j
    rfl
  have point : r = out.point := (src.output_points out).2.1
  dsimp only [KeyLinks.openingAt, StraddleLinks.openingAt, KeyLinks.toStraddleLinks]
  rw [code, address, point]

/-- Remove the casts introduced by the public occupancy flags. -/
private theorem project_shared (inc code address : F128)
    (h : (∀ l, (src.keyOpenings y).values.increment l = inc) ∧
      (∀ b, ((src.keyOpenings y).cells.cells b).code = code) ∧
      (∀ b, ((src.keyOpenings y).cells.cells b).address = address)) :
    let k := keyBatch host src.links
    let out := k.joinOutput y.result
    (host.cells out).increment = (fun _ => inc) ∧
      (k.crossing y.result).cells = (fun _ => ⟨code, address⟩) := by
  intro k out
  let fit := matchesGeometry_of_families host (geometry := .ofPlaced p.frame) y.families
  exact CrossingRegistration.cast_shared fit.load fit.store (host.cells out) (k.crossing y.result)
    inc code address h.1 h.2.1 h.2.2

/-- The reconstructed increment and key pair belong to the same cycle output. Both cells equal
their actual table evaluations. The increment cell is the increment table at the slot and cycle
point. The crossing key cells are the link opening at the output. The proof uses the bytecode
claims and the added column claims (`added`) at the cycle point. -/
theorem shared_opening
    (bc : Memory.Bytecode.ConfiguredClaimsHold a src.native (bytecodeOccupancy p.frame)
      (src.bytecode y m) (src.trace d))
    (rows : (fun j => sheetZero (view.traceRow d j)) = fieldTable (src.trace d))
    (bridge : p.frame.placement.integer.isSome = true → Option (AddedColumnClaim 256))
    (added : PacketClaims.Added view (src.addedColumns y bridge) d
      (host.cyclePoint y.after.output)) :
    let k := keyBatch host src.links
    let out := k.joinOutput y.result
    (host.cells out).increment =
      (fun _ => tableAt a (Tables.incTable (fieldTable (src.trace d)))
        (slice (host.native.batch.outputSlotPoint (host.nativeOut out)) 0 6)
        (host.cyclePoint out)) ∧
    (k.crossing y.result).cells = (src.links.openingAt out.linked out.point d).cells := by
  intro k out
  have h := shared_columns src y d m bc rows bridge added
  have reported := project_shared src y _ _ _ h
  have same : y.after.output = out := y.same
  refine ⟨?_,
    reported.2.trans ((shared_tables src d y.after.output).symm.trans
      (congrArg (fun u : host.Output =>
        (src.links.openingAt u.linked u.point d).cells) same))⟩
  have inc := reported.1
  rw [same] at inc
  exact inc

/-- Public tags separate the two sums in the concatenated list. -/
private theorem familyCount_eq_countTable (f : StraddleFamily) {T : ℕ} (j : Fin T) :
    familyCount (src.rows d) (f == .store) j =
      (Straddle.countTable (src.tables d f).table.records j.val : F128) := by
  unfold familyCount CycleSource.rows
  rw [List.filter_append, List.length_append, Nat.cast_add,
    Native.tagged_count (src.tables d .load).table f j.val,
    Native.tagged_count (src.tables d .store).table f j.val]
  cases f <;> simp

/-- The record count polynomial uses the cycle point of the same native opening. -/
private theorem countTable_eq_familyCount (f : StraddleFamily) :
    let out := (keyBatch host src.links).joinOutput y.result
    let r₃ := host.cyclePoint y.after.output ∘ Fin.cast p.trace
    (∑ j ∈ Finset.range (2 ^ p.frame.logT),
      Straddle.countTable (src.tables d f).table.records j * cubeWeight r₃ j) =
        mleAt out.point (familyCount (src.rows d) (f == .store)) := by
  intro out r₃
  have point : host.cyclePoint y.after.output = out.point :=
    (congrArg host.cyclePoint y.same).trans (src.output_points out).2.1
  unfold r₃
  rw [point]
  exact Native.interpolate_count p.trace out.point (Straddle.countTable (src.tables d f).table.records)
    (familyCount (src.rows d) (f == .store)) (familyCount_eq_countTable src d f)

/-- An occupied family returns the key count as its link target. -/
private theorem count_target (f : StraddleFamily) (occupied : (portGeometry p.frame).occupied f = true) :
    ((y.ports src.records m).family f).linkCount =
      (keyOutput host (geometry := .ofPlaced p.frame)
        (matchesGeometry_of_families host y.families) src.links y.result).count f := by
  obtain ⟨c, hc⟩ := y.has_crossing f occupied
  simp only [CycleResult.ports, hc, MemoryClaims.familyMemory, occupied, ↓reduceIte,
    KeyOutput.familyInput]

/-- The masked link equations recover both count fields even on idle reservations. -/
theorem live_counts
    (z : Draws (.ofPlaced p.frame)) (ranks : CrossingRegistration.LiveRanks src d)
    (members : EqAt (y.ports src.records m) (placedRows p.frame (p.bit d)) z) :
    let out := (keyBatch host src.links).joinOutput y.result
    let cells := host.cells out
    cells.loadCount = (fun _ => mleAt out.point (familyCount (src.rows d) false)) ∧
      cells.storeCount = (fun _ => mleAt out.point (familyCount (src.rows d) true)) := by
  intro out cells
  let fit := matchesGeometry_of_families host (geometry := .ofPlaced p.frame) y.families
  let keys := keyOutput host fit src.links y.result
  have masked := MaskedStores.eqAt members
  have counted (f : StraddleFamily) (occupied : (portGeometry p.frame).occupied f = true) :
      keys.count f = mleAt out.point (familyCount (src.rows d) (f == .store)) := by
    have mem : f ∈ occupiedFamilies (portGeometry p.frame) :=
      List.mem_filter.mpr ⟨by cases f <;> simp, occupied⟩
    have sum := linkCount_eq (.ofPlaced p.frame) f (y.ports src.records m)
      (parameters (.ofPlaced p.frame) z f) (MaskedStores.mask (placedRows p.frame (p.bit d)))
      (src.tables d f).table.row (y.fits f occupied) (ranks f mem)
    have count := masked f mem .linkCount (by cases f <;> simp [kinds])
    exact (count_target src y m f occupied).symm.trans
      (count.symm.trans (sum.trans (countTable_eq_familyCount src y d f)))
  refine Native.cast_counts fit.load fit.store (host.cells out)
    (mleAt out.point (familyCount (src.rows d) false))
    (mleAt out.point (familyCount (src.rows d) true)) ?_ ?_
  · intro h
    have lo := counted .load h
    rw [KeyOutput.count, dite_eq_left h] at lo
    exact lo
  · intro h
    have st := counted .store h
    rw [KeyOutput.count, dite_eq_left h] at st
    exact st

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.MemberFields
