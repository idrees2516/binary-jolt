import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.IdleMembers
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.CoveredCycles

/-!
# Crossing members after the integer join

The count, weight and pending-table claims share the cycle opening. The
memory reports supply the access endpoint and both shares of a store.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalMembers

open Interactive Interaction Verifier Verifier.Transcript Router.Cycles Integer.Bridge
open Reduce.Cycles (TableView)
open Reduce.Ports (StraddleFamily Vertex pointerWidth vertexIndex occupiedFamilies
  cell_cover encoded_cell digitVal StoreWriteClaims portWriteTarget)
open Reduce.Ports.Epoch1 (Geometry PlacedBits placedIndicator placedIndicator_bit placedSheets
  placedRows placedRows_unused PlacedCertificates placedRows_decode_iff Parameters parameters
  linkCount_eq portAccessMember portWriteMember MemberKind kinds selector)
open Memory.Read (accessorCount writerCount twoPartValue)
open Memory.Read.Epoch1 (memoryFold readShare)
open Protocol.EvalContext (mleAt)
open Constraints.Run.Epoch1 (familyCount)
open Spec.Epoch1 (Shape Instance PlacedHeader)
open CrossingRegistration
open Commitment (Bundle Committed reader)
open private CrossingWeight.find_scale from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.WeightBinding
open private Native.tagged_count Native.interpolate_count from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.PlacedCount
open private CycleSource.link_member CycleSource.cycle_slice from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.PendingMembers
open private CycleSource.reader_count CycleSource.endpoint_at CycleSource.cast_access
  CycleSource.access_table_at from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.StoreEndpoints

open BinaryJoltQed.Records.PublicTiles (cubeWeight)
open private IdleMembers.transport_counts IdleMembers.protect from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.IdleMembers

variable {a : Admitted} {o : ConfiguredOracles a} {v : TableView a o.bundle} {p : Placement v}
    {host : JoinHost a o} (source : CycleSource host p) (y : CycleResult host source.links p) (d : o.bundle.Data)
    (m : MemoryClaims (geometry := portGeometry p.frame) source.native v
      ((Crossings.fromRouter y.after).sources source.records))

/-- The late beta draw combines the two separate crossing weights. -/
private theorem combine (separate : CrossingWeight.Separate source y.result d) :
    CrossingWeight.Combined source y.result d y.after.betas := by
  let out := (keyBatch host source.links).joinOutput y.result
  dsimp only [CrossingWeight.Combined]
  intro f active c selected
  have occupied : f ∈ occupiedFamilies (Geometry.ofPlaced p.frame).ports :=
    List.mem_filter.mpr ⟨by cases f <;> simp, active⟩
  rw [← source.layout.1] at occupied
  obtain ⟨g, mem, rfl⟩ := List.mem_map.mp occupied
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
  have found := CrossingWeight.selected_index source out i hi
  have pair := separate _ active _ found
  obtain ⟨j, selects⟩ := CrossingWeight.find_scale (host.registered.crossings[i]).family
    (host.scalarAlpha out.linked.statement) (host.bitPoint out) _
    host.registered.crossings
    (host.registered.crossingWeights (List.ofFn out.values))
    host.families.crossingCount found
  have same := Option.some.inj (selected.symm.trans (selects y.after.betas))
  subst c
  exact congrArg (fun t : F128 × F128 => t.1 + y.after.betas j * t.2) pair.symm


/-- Counting the concatenated rows restricts to the table with the requested tag. -/
private theorem counted (f : StraddleFamily) {T : ℕ} (j : Fin T) :
    familyCount (Placed.rows p d) (f == .store) j =
      (Straddle.countTable (Placed.table p d f).records j.val : F128) := by
  unfold familyCount Placed.rows
  rw [List.filter_append, List.length_append, Nat.cast_add,
    Native.tagged_count (Placed.table p d .load) f j.val,
    Native.tagged_count (Placed.table p d .store) f j.val]
  cases f <;> simp

/-- The count member and the router use the same cycle coordinates. -/
private theorem at_point (f : StraddleFamily) :
    let out := (keyBatch host source.links).joinOutput y.result
    let r₃ := host.cyclePoint y.after.output ∘ Fin.cast p.trace
    (∑ j ∈ Finset.range (2 ^ p.frame.logT),
      Straddle.countTable (Placed.table p d f).records j * cubeWeight r₃ j) =
        mleAt out.point (familyCount (Placed.rows p d) (f == .store)) := by
  intro out r₃
  have point : host.cyclePoint y.after.output = out.point :=
    (congrArg host.cyclePoint y.same).trans (source.output_points out).2.1
  unfold r₃
  rw [point]
  exact Native.interpolate_count p.trace out.point (Straddle.countTable (Placed.table p d f).records)
    (familyCount (Placed.rows p d) (f == .store)) (counted (p := p) d f)

/-- The crossing entry selects the corresponding count field. -/
private theorem count_target (f : StraddleFamily) (occupied : (portGeometry p.frame).occupied f = true) :
    ((y.ports source.records m).family f).linkCount =
      (keyOutput host (geometry := .ofPlaced p.frame)
        (matchesGeometry_of_families host y.families) source.links y.result).count f := by
  obtain ⟨c, hc⟩ := y.has_crossing f occupied
  simp only [CycleResult.ports, hc, MemoryClaims.familyMemory, occupied, ↓reduceIte,
    KeyOutput.familyInput]

/-- Transport the native counts to the family selected by placement. -/
private theorem count_claim
    (counts :
      let out := (keyBatch host source.links).joinOutput y.result
      (host.cells out).loadCount = (fun _ => mleAt out.point (familyCount (Placed.rows p d) false)) ∧
      (host.cells out).storeCount = (fun _ => mleAt out.point (familyCount (Placed.rows p d) true)))
    (f : StraddleFamily) (active : (portGeometry p.frame).occupied f = true) :
    let out := (keyBatch host source.links).joinOutput y.result
    ((y.ports source.records m).family f).linkCount =
      mleAt out.point (familyCount (Placed.rows p d) (f == .store)) := by
  intro out
  let fit := matchesGeometry_of_families host (geometry := .ofPlaced p.frame) y.families
  have casted := IdleMembers.transport_counts fit.load fit.store (host.cells out)
    (mleAt out.point (familyCount (Placed.rows p d) false))
    (mleAt out.point (familyCount (Placed.rows p d) true)) counts.1 counts.2
  refine (count_target source y m f active).trans ?_
  change (Geometry.ofPlaced p.frame).ports.occupied f = true at active
  cases f with
  | load =>
    rw [KeyOutput.count, dite_eq_left active]
    exact congrFun casted.1 active
  | store =>
    rw [KeyOutput.count, dite_eq_left active]
    exact congrFun casted.2 active

/-- Each active reader occurs once in the endpoint vector. -/
private theorem access_claim (memory : ValueSupport.Reports source y d m)
    (dec : CrossingWeight.Decode source d) (f : StraddleFamily)
    (mem : f ∈ occupiedFamilies (portGeometry p.frame))
    (q : Parameters (.ofPlaced p.frame) f) :
    let I := y.ports source.records m
    (portAccessMember (.ofPlaced p.frame) f I q).sum (placedRows p.frame (p.bit d)) =
      (I.family f).memory.accessClaim := by
  intro I
  let g := portGeometry p.frame
  let ports := (readPlan g).toPortPlan
  let sources := (Crossings.fromRouter y.after).sources source.records
  let rd := Memory.Read.ConfiguredOutput.native ports m.read
  let report := Composition.MemoryClaims.portReport (config := readConfig source.native)
    ports m.read
  obtain ⟨j, hj, lookup⟩ := List.mem_iff_getElem.mp mem
  let i : Fin (accessorCount ports) := ⟨j, hj.trans_eq (CycleSource.reader_count g).symm⟩
  let index := Fin.castAdd (writerCount ports) i
  have family : readerFamily g i = f := by
    refine Eq.trans ?_ lookup
    exact List.getD_eq_getElem _ _ hj
  have unique : (occupiedFamilies g).Nodup :=
    List.Nodup.filter _ (by decide : [StraddleFamily.load, StraddleFamily.store].Nodup)
  have pos : (occupiedFamilies g).idxOf f = i.val := by
    rw [← lookup]
    exact unique.idxOf_getElem _ hj
  have active : (portGeometry p.frame).occupied f = true := (List.mem_filter.mp mem).2
  obtain ⟨entry, found⟩ := y.has_crossing f active
  have fields : (I.family f).memory.accessClaim =
        (List.ofFn report.endpoints).getD i.val 0 ∧
      (I.family f).memory.fold = memoryFold (readPlan g) report.draws.2 := by
    simp only [I, CycleResult.ports, found, MemoryClaims.familyMemory, active, ↓reduceIte,
      KeyOutput.familyInput]
    exact ⟨congrArg (fun k => (List.ofFn report.endpoints).getD k 0) pos, rfl⟩
  let reads := sources.reads f d
  have table := CycleSource.access_table_at g source.native sources d rd report i
  dsimp only at table
  rw [family] at table
  refine (source.access_eq y m d f active (placedRows p.frame (p.bit d)) q
    (dec f mem)).trans ?_
  change (I.family f).memory.fold * twoPartValue I.shared.address I.shared.read
    (fun k j => readShare reads.records reads.memoryWeight k.val j.val) =
      (I.family f).memory.accessClaim
  rw [fields.1, fields.2]
  refine Eq.trans ?_ ((CycleSource.endpoint_at report.endpoints index).trans
    (congrFun memory.endpoints index)).symm
  refine Eq.trans ?_ table
  exact congrArg (memoryFold (readPlan g) report.draws.2 * ·)
    (CycleSource.cast_access p.ram p.trace rd.aRam rd.r₄
      (readShare reads.records reads.memoryWeight))

/-- The protection weight folds the two store shares. -/
private theorem write_claim (memory : ValueSupport.Reports source y d m)
    (dec : CrossingWeight.Decode source d)
    (mem : StraddleFamily.store ∈ occupiedFamilies (portGeometry p.frame))
    (q : Parameters (.ofPlaced p.frame) .store) :
    let I := y.ports source.records m
    (portWriteMember (.ofPlaced p.frame) .store I q).sum (placedRows p.frame (p.bit d)) =
      portWriteTarget (I.family .store).memory.writeClaims q.protectionWeight := by
  intro I
  have active : (portGeometry p.frame).occupied .store = true := (List.mem_filter.mp mem).2
  obtain ⟨protectedEq, writtenEq⟩ := memory.store active
  refine (source.write_eq y m d active (placedRows p.frame (p.bit d)) q
    (dec .store mem)).trans ?_
  refine Eq.trans ?_ (IdleMembers.protect (I.family .store).memory.writeClaims q.protectionWeight)
  exact congrArg₂ (· + ·) writtenEq.symm (congrArg (q.protectionWeight.getD 0 * ·) protectedEq.symm)

/-- Decoded rows include the inactive increment condition. -/
private theorem certificates (dec : CrossingWeight.Decode source d) (f : StraddleFamily)
    (mem : f ∈ occupiedFamilies (portGeometry p.frame)) :
    PlacedCertificates p.frame (p.bit d) f := by
  refine (placedRows_decode_iff p.frame (p.bit d) f ?_).mpr (dec f mem)
  intro store g zero
  have h := dec f mem g
  by_cases live : vertexIndex g < (Geometry.ofPlaced p.frame).live f
  · simp [selector, Reduce.Ports.bitValue, live] at zero
  rw [ite_eq_right live] at h
  exact h.2.2 store

/-- The same cycle report supplies the two separate weights, native counts
and pending table targets. The read and value reports supply the RAM endpoints.
The late vector remains arbitrary, including a zero protection coefficient.
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs::prepare_ports`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/straddle/members.rs::PortFamily::plan_straddle` -/
private theorem of_reports (route : CrossingWeight.Route source d)
    (dec : CrossingWeight.Decode source d)
    {stmt : host.Statement} (fields : ∃ tr, CycleSupport.Fields source stmt d tr y.result)
    (counts :
      let out := (keyBatch host source.links).joinOutput y.result
      (host.cells out).loadCount = (fun _ => mleAt out.point (familyCount (Placed.rows p d) false)) ∧
      (host.cells out).storeCount = (fun _ => mleAt out.point (familyCount (Placed.rows p d) true)))
    (memory : ValueSupport.Reports source y d m) :
    JointHostSupport.Members source y m d := by
  obtain ⟨_, fields⟩ := fields
  obtain ⟨link, _, _, _, _, _, _, _, joined, keys, pending, _⟩ := fields
  have separate := ((CrossingWeight.physical_openings_iff source y.result d route dec).mp
    ⟨joined, keys⟩).2.2
  have combined := combine source y d separate
  let out := (keyBatch host source.links).joinOutput y.result
  let I := y.ports source.records m
  have bits : (y.ports source.records m).shared.wordBits =
      Protocol.EvalContext.slice (host.native.view stmt).slotPoint 0 6 := by
    have slot := (source.output_points out).1.trans
      (congrArg (fun x => (host.native.view x).slotPoint) link)
    exact memory.point.trans ((CycleSource.cycle_slice source y).trans
      (congrArg (fun x => Protocol.EvalContext.slice x 0 6) slot))
  intro z f mem k listed
  have active : (portGeometry p.frame).occupied f = true := (List.mem_filter.mp mem).2
  let G := Geometry.ofPlaced p.frame
  let q := parameters G z f
  have cert := certificates source d dec f mem I q
  cases k with
  | linkWeights =>
    exact (CrossingWeight.combined_iff_members source y d m
      (fun family _ => parameters G z family)).mp combined f active
  | linkCount =>
    have sum := linkCount_eq G f I q (placedRows p.frame (p.bit d))
      (source.tables d f).table.row (y.fits f active) (dec f mem)
    exact (sum.trans (at_point source y d f)).trans
      (count_claim source y d m counts f active).symm
  | linkTable =>
    refine (CycleSource.link_member source y m d f active q (dec f mem)).mpr ?_
    rw [bits]
    exact pending f mem
  | oneHot => exact cert.1
  | portAccess => exact access_claim source y d m memory dec f mem q
  | portWrite =>
    cases f with
    | load => exact False.elim ((show MemberKind.portWrite ∉ kinds .load by decide) listed)
    | store => exact write_claim source y d m memory dec mem (parameters G z .store)
  | portBounds => exact cert.2.2
  | portOneHot => exact cert.2.1

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalMembers
