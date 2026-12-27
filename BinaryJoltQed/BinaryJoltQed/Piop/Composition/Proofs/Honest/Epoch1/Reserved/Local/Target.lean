import BinaryJoltQed.Piop.Composition.Proofs.Reduction.RamExit
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.PhysicalWeights

/-!
# The RAM target of the selected crossing inputs

Each registered family contributes its two old words at the common slot
prefix. Reader order is the order of the occupied families. Only committed
stores contribute to the history against which these words are read.
-/

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalTarget

open Interactive Verifier Verifier.Transcript Router.Cycles CrossingRegistration
open Integer.Bridge (JoinHost)
open Integer.Bridge.JoinHost (CrossingInput)
open Router.Slots.Virtual
open VirtualOperands (routedSum)
open Reduce.Cycles (TableView)
open Reduce.Ports (occupiedFamilies)
open Reduce.Ports.Epoch1 (Geometry liveRecords_bounds)
open Memory.Read (portRamVal)
open Memory.Read.Epoch1
open Ports.Epoch1 (CommittedRecord portWrite cycleWrite)
open Constraints.Run.Epoch1 (nativeWrite scanWrite scanWord crossingPort)
open private Reduce.Ports.Epoch1.live_length from
  BinaryJoltQed.Piop.Reduce.Ports.Proofs.Epoch1.Memory
open private CrossingRegistration.ignore_loads CrossingRegistration.writer_list
  CrossingRegistration.native_history CrossingRegistration.reader_order
  CrossingRegistration.reader_mem CrossingRegistration.parts_sum
  CrossingRegistration.crossing_part CrossingRegistration.old_bit from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.RamExit

variable {a : Admitted} {o : ConfiguredOracles a} {host : JoinHost a o}
    {view : TableView a o.bundle} {p : Placement view}

/-- The physical read table uses the strict prefix of the writes in the scan. -/
private theorem scan_matches (source : CycleSource host p) (d : o.bundle.Data)
    (s : MemorySources o.bundle) (same : s.records = source.records)
    (hot : ∀ j, ∀ c ∈ Protocol.Layout.bytecodeChunks a.widths ++ Protocol.Layout.ramChunks a.widths,
      Protocol.Tables.OneHot (source.trace d j) c.1 c.2)
    (k : Fin (2 ^ a.logKRam)) (z : Fin 64) (j : Fin (2 ^ a.logT)) :
    portRamVal (readConfig source.native)
      (readHooks (geometry := portGeometry p.frame) source.native s) (source.trace d) d k z j =
      Straddle.wordBits (scanWord (source.trace d) a.widths (Placed.rows p d) source.native.pub
        j.val k.val) z.val := by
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
  refine (portRamVal_history (config := readConfig source.native) (oracle := o.bundle)
    CharTwo.add_self_eq_zero (readPlan g) (fun i data => s.reads (readerFamily g i) data)
    (fun _ data => s.records .store data) (source.trace d) d _ _
    (CrossingRegistration.native_history (readConfig source.native) (source.trace d) hot) k z j).trans ?_
  rw [writers]
  have prefixEq := Ports.Epoch1.history_congr (Ports.Ram.ofFin source.native.pub.initialRam)
    (cycleWrite (nativeWrite (source.trace d) a.widths source.native.pub)
      (source.records .store d))
    (scanWrite (source.trace d) a.widths (Placed.rows p d) source.native.pub) j.val
    (fun l hl w => by
      simp only [scanWrite, ite_eq_left (lt_trans hl j.isLt), cycleWrite, writes])
  exact congrArg (fun ram => (Straddle.wordBits (ram k.val) z.val : F128)) prefixEq

variable (source : CycleSource host p) (y : CycleResult host source.links p) (d : o.bundle.Data)

/-- The family list contains no duplicate, so lookup recovers each crossing input. -/
private theorem registered_input (c : CrossingInput o.bundle)
    (mem : c ∈ host.crossingInputs y.after.output y.after.betas) :
    Crossings.fromRouter y.after c.crossing.family = some c := by
  have order := y.layout.1
  have distinct : ((host.crossingInputs y.after.output y.after.betas).map
      (fun e => e.crossing.family)).Nodup := by
    rw [order]
    exact (show [Straddle.Family.load, .store].Nodup by decide).filter (portGeometry p.frame).occupied
  unfold Crossings.fromRouter
  cases hit : (host.crossingInputs y.after.output y.after.betas).find?
      (fun e => e.crossing.family == c.crossing.family) with
  | none => exact False.elim (List.find?_eq_none.mp hit c mem (by simp))
  | some e =>
    exact congrArg some (List.inj_on_of_nodup_map distinct
      (List.mem_of_find?_eq_some hit) mem
      (eq_of_beq (List.find?_some (p := fun r : CrossingInput o.bundle =>
        r.crossing.family == c.crossing.family) hit)))

/-- The two RAM lanes of each crossing add to the memory target in reader order. -/
private theorem ram_sum
    (placed : ∀ c ∈ host.registered.crossings, c.ramSources = Placed.ram p source.native)
    (x : Fin 6 → F128) (alpha : F128)
    (point : host.bitPoint y.after.output = x)
    (scale : host.scalarAlpha y.after.output.linked.statement = alpha) :
    let g := portGeometry p.frame
    let s := (Crossings.fromRouter y.after).sources source.records
    let ram := scanWord (source.trace d) a.widths (Placed.rows p d) source.native.pub
    routedSum (gatherParts a.logT (host.registered.crossings.flatMap fun c => [c.gather, c.ram]) alpha x d) .memory =
      virtualTarget ram x (List.ofFn fun i => s.reads (readerFamily g i) d) := by
  intro g s ram
  have order : (host.crossingInputs y.after.output y.after.betas).map
      (fun e => e.crossing.family) = occupiedFamilies g := y.layout.1
  have list : (List.ofFn fun i => s.reads (readerFamily g i) d) =
      (occupiedFamilies g).map fun f => s.reads f d := by
    simp only [← CrossingRegistration.reader_order, List.map_ofFn, Function.comp_def]
  rw [CrossingRegistration.parts_sum, ← (host.crossingInputs_order y.after).1,
    virtualTarget, list, ← order, List.map_map, List.map_map, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c mem
  have inReg : c.crossing ∈ host.registered.crossings := by
    rw [← (host.crossingInputs_order y.after).1]
    exact List.mem_map.mpr ⟨c, mem, rfl⟩
  have coeff : c.alpha = alpha ∧ c.bitPoint = x := by
    obtain ⟨pair, _, rfl⟩ := List.mem_map.mp mem
    exact ⟨scale, point⟩
  have eq := registered_input source y c mem
  have live : c.crossing.table.live = (Geometry.ofPlaced p.frame).live c.crossing.family := by
    change c.crossing.shape.census.live = _
    rewrite [(y.layout.2 c mem).1]
    rfl
  have lane (l : Fin 2) : c.lane l = fun i =>
      alpha * ∑ b : Fin (2 ^ 6), Integer.cubeWeight x b.val * c.crossing.laneWeight l i b.val := by
    funext i
    rw [CrossingInput.lane, coeff.1, coeff.2]
  simp only [Function.comp_apply, s, MemorySources.reads, Crossings.sources, eq, lane]
  rw [source.records_eq]
  refine CrossingRegistration.crossing_part a.logT d c.crossing (.ofPlaced p.frame)
    (source.tables d c.crossing.family).table.row ram x alpha live ?_
  intro l i z
  rw [placed c.crossing inReg]
  have old : (Placed.ram p source.native).old d
      (Ports.PortId.ofStraddle c.crossing.family).familyIndex l.val i z.val =
      (Straddle.pairBits (Placed.oldPair p source.native d c.crossing.family i)
        l.val z.val : F128) := by
    generalize c.crossing.family = f
    cases f <;> rfl
  rw [old]
  exact CrossingRegistration.old_bit ram ((source.tables d c.crossing.family).table.row i) l z

/-- An epoch-1 plan has no comparison claims. The virtual target suffices. -/
private theorem folded
    (hot : ∀ j, ∀ c ∈ Protocol.Layout.bytecodeChunks a.widths ++ Protocol.Layout.ramChunks a.widths,
      Protocol.Tables.OneHot (source.trace d j) c.1 c.2)
    (dec : CrossingWeight.Decode source d) (x : Fin 6 → F128) :
    let g := portGeometry p.frame
    let s := (Crossings.fromRouter y.after).sources source.records
    let ram := scanWord (source.trace d) a.widths (Placed.rows p d) source.native.pub
    let hooks := readHooks (geometry := g) source.native s
    ∀ memory : Fin (Memory.Read.memoryReads (readPlan g).toPortPlan) → F128, (∀ i,
      memory i = virtualTarget ram x (List.ofFn fun i => s.reads (readerFamily g i) d)) →
      Memory.Read.FoldedReadsHold (readConfig source.native) hooks (source.trace d) d x memory := by
  intro g s ram hooks memory target
  let reads := fun i (data : o.bundle.Data) => s.reads (readerFamily g i) data
  let writes := fun (_ : Fin (Memory.Read.writerCount (readPlan g).toPortPlan))
    (data : o.bundle.Data) => s.records .store data
  have bounds : ∀ i, ∀ r ∈ (reads i d).records,
      r.cycle < 2 ^ a.logT ∧ r.InRam (2 ^ a.logKRam) := by
    intro i
    let f := readerFamily g i
    have fm : f ∈ occupiedFamilies g := CrossingRegistration.reader_mem g i
    have occ : g.occupied f = true := (List.mem_filter.mp fm).2
    change ∀ r ∈ source.records f d, r.cycle < 2 ^ a.logT ∧ r.InRam (2 ^ a.logKRam)
    rw [source.records_eq, ← p.trace, ← p.ram]
    exact liveRecords_bounds (.ofPlaced p.frame) f
      (Reduce.Ports.Epoch1.placedRows p.frame (p.bit d)) (source.tables d f).table.row
      (y.fits f occ) (dec f fm)
  apply (foldedReadsHold_iff_virtualReadsHold (readPlan g) hooks (source.trace d) d x memory).mpr
  exact virtualReadsHold_recordHooks (config := readConfig source.native)
    (oracle := o.bundle) (readPlan g) reads writes (source.trace d) d ram x
    (scan_matches source d s rfl hot)
    (fun i r hr => (bounds i r hr).1) (fun i r hr => (bounds i r hr).2) memory target

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalTarget
