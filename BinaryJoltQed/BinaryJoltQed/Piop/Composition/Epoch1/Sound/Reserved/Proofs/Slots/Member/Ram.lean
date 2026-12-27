import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.ActiveWeights
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.ActiveExit
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.CoveredCycles

/-!
# The reserved join's RAM port

The initial M products all route to the trace. Only the two crossing
families can contribute to the memory field. Their old words use the scan
of the original committed records. The masked ranks supply the bounds for
that scan, including when an occupied family has no live ranks.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.MemberRam

open CrossingRegistration
open Interactive Interaction Verifier Verifier.Transcript Router.Cycles
open Integer.Bridge (JoinHost)
open Integer.Bridge.JoinHost (CrossingInput)
open Router.Slots.Virtual
open VirtualOperands (Weight routedSum)
open Reduce.Cycles (TableView)
open Reduce.Ports (PortGeometry occupiedFamilies)
open Reduce.Ports.Epoch1 (Geometry liveRecords liveRecords_bounds)
open Memory.Read (ReadConfig ReadBits readFieldTable portRamVal VirtualReadsHold)
open Memory.Read.Epoch1
open Ports.Epoch1 (CommittedRecord history portWrite cycleWrite)
open Constraints.Run.Epoch1 (nativeWrite scanWrite scanWord crossingPort)
open Reduce.Ports.Epoch1 (placedRows RanksDecode)
open Memory.Read (FoldedReadsHold)
open private Reduce.Ports.Epoch1.live_length from
  BinaryJoltQed.Piop.Reduce.Ports.Proofs.Epoch1.Memory
open private CrossingRegistration.native_history CrossingRegistration.ignore_loads CrossingRegistration.writer_list CrossingRegistration.reader_order CrossingRegistration.reader_mem CrossingRegistration.crossing_part CrossingRegistration.old_bit CrossingRegistration.parts_sum CrossingRegistration.occupied_exit CrossingRegistration.exit_fields from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.RamExit
open private CrossingRegistration.field_at from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.TransportedMemory
open private Memory.Read.Epoch1.charP_of_two from
  BinaryJoltQed.Piop.Memory.Read.Proofs.Epoch1.Records

section General

variable {B : OracleBundle} {a : Admitted} {o : ConfiguredOracles a}
    {view : TableView a o.bundle} {p : Placement view} {host : JoinHost a o}
    (src : CycleSource host p)

/-- The store prefix in the read protocol evaluates to the old word of the scan. -/
private theorem scan_matches (d : o.bundle.Data)
    (s : MemorySources o.bundle) (same : s.records = src.records)
    (hot : ∀ j, ∀ c ∈ Protocol.Layout.bytecodeChunks a.widths ++ Protocol.Layout.ramChunks a.widths,
      Protocol.Tables.OneHot (src.trace d j) c.1 c.2)
    (k : Fin (2 ^ a.logKRam)) (z : Fin 64) (j : Fin (2 ^ a.logT)) :
    portRamVal (readConfig src.native)
      (readHooks (geometry := portGeometry p.frame) src.native s) (src.trace d) d k z j =
      Straddle.wordBits (scanWord (src.trace d) a.widths (src.rows d) src.native.pub
        j.val k.val) z.val := by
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
  refine (portRamVal_history (config := readConfig src.native) (oracle := o.bundle)
    CharTwo.add_self_eq_zero (readPlan g) (fun i data => s.reads (readerFamily g i) data)
    (fun _ data => s.records .store data) (src.trace d) d _ _
    (CrossingRegistration.native_history (readConfig src.native) (src.trace d) hot) k z j).trans ?_
  rw [writers]
  have prefixEq := Ports.Epoch1.history_congr (Ports.Ram.ofFin src.native.pub.initialRam)
    (cycleWrite (nativeWrite (src.trace d) a.widths src.native.pub)
      (src.records .store d))
    (scanWrite (src.trace d) a.widths (src.rows d) src.native.pub) j.val
    (fun l hl w => by
      simp only [scanWrite, ite_eq_left (lt_trans hl j.isLt), cycleWrite, writes])
  exact congrArg (fun ram => (Straddle.wordBits (ram k.val) z.val : F128)) prefixEq

/-- Dropping trace-only gathers leaves the memory part unchanged. -/
private theorem trace_prefix (logT : ℕ) (d : B.Data) (pre rest : List (RoutedGather B))
    (alpha : F128) (x : Fin 6 → F128)
    (trace : ∀ g ∈ pre, ∀ z ∈ g.products, z.route = .trace) :
    routedSum (gatherParts logT (pre ++ rest) alpha x d) .memory =
      routedSum (gatherParts logT rest alpha x d) .memory := by
  have gone : ((gatherParts logT pre alpha x d).filter (·.1 == .memory)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro pair mem
    obtain ⟨g, hg, prod⟩ := List.mem_flatMap.mp mem
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp prod
    simp [trace g hg z hz]
  rw [show gatherParts logT (pre ++ rest) alpha x d =
    gatherParts logT pre alpha x d ++ gatherParts logT rest alpha x d by
      simp only [gatherParts, List.flatMap_append]]
  unfold routedSum
  rw [List.filter_append, gone, List.nil_append]

variable (y : CycleResult host src.links p) (d : o.bundle.Data)

/-- Family order is duplicate-free. A registered input is therefore found by its tag. -/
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

/-- The RAM contribution of each occupied family uses the common prefix
multiplier and the low six coordinates of the native slot point. -/
private theorem ram_sum
    (placed : ∀ c ∈ host.registered.crossings, c.ramSources = Placed.ram p src.native)
    (x : Fin 6 → F128) (alpha : F128)
    (point : host.bitPoint y.after.output = x)
    (scale : (host.crossingPrefix y.after).map (fun e => (e.ram, e.alpha)) =
      host.registered.ram.map (fun g => (g, alpha)))
    (pre : List (RoutedGather o.bundle))
    (pairs : host.registered.gathers = pre ++ host.registered.crossings.flatMap
      (fun c => [c.gather, c.ram]))
    (trace : ∀ g ∈ pre, ∀ z ∈ g.products, z.route = .trace) :
    let g := portGeometry p.frame
    let s := (Crossings.fromRouter y.after).sources src.records
    let ram := scanWord (src.trace d) a.widths (src.rows d) src.native.pub
    routedSum (gatherParts a.logT host.registered.gathers alpha x d) .memory =
      virtualTarget ram x (List.ofFn fun i => s.reads (readerFamily g i) d) := by
  intro g s ram
  have order : (host.crossingInputs y.after.output y.after.betas).map
      (fun e => e.crossing.family) = occupiedFamilies g := y.layout.1
  have list : (List.ofFn fun i => s.reads (readerFamily g i) d) =
      (occupiedFamilies g).map fun f => s.reads f d := by
    simp only [← CrossingRegistration.reader_order, List.map_ofFn, Function.comp_def]
  rw [pairs, trace_prefix a.logT d pre _ alpha x trace, CrossingRegistration.parts_sum, ← (host.crossingInputs_order y.after).1,
    virtualTarget, list, ← order, List.map_map, List.map_map, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c mem
  have inReg : c.crossing ∈ host.registered.crossings := by
    rw [← (host.crossingInputs_order y.after).1]
    exact List.mem_map.mpr ⟨c, mem, rfl⟩
  have coeff : c.alpha = alpha ∧ c.bitPoint = x := by
    have member : (c.crossing.ram, c.alpha) ∈
        (host.crossingPrefix y.after).map (fun e => (e.ram, e.alpha)) :=
      List.mem_map.mpr ⟨c.toPrefix (host.cyclePoint y.after.output),
        List.mem_map.mpr ⟨c, mem, rfl⟩, rfl⟩
    rw [scale] at member
    obtain ⟨_, _, eq⟩ := List.mem_map.mp member
    refine ⟨(congrArg Prod.snd eq).symm, ?_⟩
    obtain ⟨pair, _, rfl⟩ := List.mem_map.mp mem
    exact point
  have eq := registered_input src y c mem
  have live : c.crossing.table.live = (Geometry.ofPlaced p.frame).live c.crossing.family := by
    change c.crossing.shape.census.live = _
    rewrite [(y.layout.2 c mem).1]
    rfl
  have lane (l : Fin 2) : c.lane l = fun i =>
      alpha * ∑ b : Fin (2 ^ 6), Integer.cubeWeight x b.val * c.crossing.laneWeight l i b.val := by
    funext i
    rw [CrossingInput.lane, coeff.1, coeff.2]
  simp only [Function.comp_apply, s, MemorySources.reads, Crossings.sources, eq, lane]
  rw [src.records_eq]
  refine CrossingRegistration.crossing_part a.logT d c.crossing (.ofPlaced p.frame)
    (src.tables d c.crossing.family).table.row ram x alpha live ?_
  intro l i z
  rw [placed c.crossing inReg]
  have old : (Placed.ram p src.native).old d
      (Ports.PortId.ofStraddle c.crossing.family).familyIndex l.val i z.val =
      (Straddle.pairBits (Placed.oldPair p src.native d c.crossing.family i)
        l.val z.val : F128) := by
    generalize c.crossing.family = f
    cases f <;> rfl
  rw [old]
  exact CrossingRegistration.old_bit ram ((src.tables d c.crossing.family).table.row i) l z

/-- The folded read identities determine the memory target using the
bounds of the live ranks in each reserved family. -/
private theorem target_of_virtual
    (hot : ∀ j, ∀ c ∈ Protocol.Layout.bytecodeChunks a.widths ++ Protocol.Layout.ramChunks a.widths,
      Protocol.Tables.OneHot (src.trace d j) c.1 c.2)
    (ranks : ∀ f ∈ occupiedFamilies (portGeometry p.frame),
      RanksDecode (.ofPlaced p.frame) f (MaskedStores.mask (placedRows p.frame (p.bit d)) f)
        (src.tables d f).table.row)
    (x : Fin 6 → F128)
    (index : Fin (Memory.Read.memoryReads (readPlan (portGeometry p.frame)).toPortPlan)) :
    let g := portGeometry p.frame
    let s := (Crossings.fromRouter y.after).sources src.records
    let ram := scanWord (src.trace d) a.widths (src.rows d) src.native.pub
    let hooks := readHooks (geometry := g) src.native s
    ∀ memory, VirtualReadsHold (readConfig src.native) hooks (src.trace d) d x memory →
      memory index = virtualTarget ram x (List.ofFn fun i => s.reads (readerFamily g i) d) := by
  intro g s ram hooks memory virt
  let reads := fun i (data : o.bundle.Data) => s.reads (readerFamily g i) data
  let writes := fun (_ : Fin (Memory.Read.writerCount (readPlan g).toPortPlan))
    (data : o.bundle.Data) => s.records .store data
  have bounds : ∀ i, ∀ r ∈ (reads i d).records,
      r.cycle < 2 ^ a.logT ∧ r.InRam (2 ^ a.logKRam) := by
    intro i
    let f := readerFamily g i
    have fm : f ∈ occupiedFamilies g := CrossingRegistration.reader_mem g i
    have occ : g.occupied f = true := (List.mem_filter.mp fm).2
    change ∀ r ∈ src.records f d, r.cycle < 2 ^ a.logT ∧ r.InRam (2 ^ a.logKRam)
    rw [src.records_eq, ← p.trace, ← p.ram]
    exact liveRecords_bounds (.ofPlaced p.frame) f
      (MaskedStores.mask (placedRows p.frame (p.bit d))) (src.tables d f).table.row
      (y.fits f occ) (ranks f fm)
  let value := virtualTarget ram x (List.ofFn fun i => reads i d)
  have correct := virtualReadsHold_recordHooks (config := readConfig src.native)
    (oracle := o.bundle) (readPlan g) reads writes (src.trace d) d ram x
    (scan_matches src d s rfl hot)
    (fun i r hr => (bounds i r hr).1) (fun i r hr => (bounds i r hr).2)
    (fun _ => value) (fun _ => rfl)
  exact (virt index).trans (correct index).symm

/-- An absent family contributes no field. With either family present the
single folded target is the whole port vector. -/
private theorem ports
    (placed : ∀ c ∈ host.registered.crossings, c.ramSources = Placed.ram p src.native)
    (pre : List (RoutedGather o.bundle))
    (pairs : host.registered.gathers = pre ++ host.registered.crossings.flatMap
      (fun c => [c.gather, c.ram]))
    (trace : ∀ g ∈ pre, ∀ z ∈ g.products, z.route = .trace)
    (v : VirtualOutput ⟨a.logT⟩ host.exit)
    (prefixEq : Join.prefixOf host.registered.gathers
      (host.slots y.after.output.linked.statement) = some v)
    (slots : host.native.batch.outputSlotPoint (host.nativeOut y.after.output) =
      v.claims.slotPoint)
    (scale : (host.crossingPrefix y.after).map (fun e => (e.ram, e.alpha)) =
      host.registered.ram.map (fun g => (g, v.alpha)))
    (ranks : LiveRanks src d)
    (hot : ∀ j, ∀ c ∈ Protocol.Layout.bytecodeChunks a.widths ++ Protocol.Layout.ramChunks a.widths,
      Protocol.Tables.OneHot (src.trace d j) c.1 c.2) :
    let g := portGeometry p.frame
    let s := (Crossings.fromRouter y.after).sources src.records
    FoldedReadsHold (readConfig src.native) (readHooks (geometry := g) src.native s)
      (src.trace d) d (y.reads src.native).toInput.p (fun _ => (slotTarget g y.fields).getD 0) →
    v.port = honestPortFields a.logT host.registered.gathers host.exit v.alpha v.prefixPoint d := by
  intro g s folded
  have shape : host.exit = memoryExitShape g :=
    (congrArg Join.Families.exitShape y.families).trans (cycleFamilies_exit _ _)
  by_cases empty : occupiedFamilies g = []
  · have size : host.exit.fieldCount = 0 := by
      rw [shape, memoryExitShape]
      simp only [occupiedFamilies, List.filter_cons, List.filter_nil] at empty
      cases hl : g.occupied .load <;> cases hs : g.occupied .store <;>
        first | rfl | simp [hl, hs] at empty
    funext i
    exact (Nat.not_lt_zero i.val (size ▸ i.isLt)).elim
  have virt := (foldedReadsHold_iff_virtualReadsHold (readPlan g)
    (readHooks (geometry := g) src.native s) (src.trace d) d (y.reads src.native).toInput.p
    (fun _ => (slotTarget g y.fields).getD 0)).mp folded
  obtain ⟨positive, single⟩ := CrossingRegistration.occupied_exit _ empty
  have point : host.bitPoint y.after.output = v.prefixPoint := by
    rw [JoinHost.bitPoint, slots]
    funext b
    exact dite_eq_left (show b.val < 17 from lt_trans b.isLt (by decide : 6 < 17))
  have bit : (y.reads src.native).toInput.p = v.prefixPoint :=
    congrArg (fun r : Fin 17 → F128 => fun b : Fin 6 => r (Router.Slots.bitSlot b)) slots
  rw [bit] at virt
  refine CrossingRegistration.exit_fields _ single shape y.fields v.port ?_
    (gatherParts a.logT host.registered.gathers v.alpha v.prefixPoint d) ?_
  · intro i
    dsimp only [CycleResult.fields, Function.comp_apply]
    rewrite [CrossingRegistration.field_at, prefixEq]
    rfl
  · rw [ram_sum src y d placed _ _ point scale pre pairs trace]
    exact target_of_virtual src y d hot ranks v.prefixPoint ⟨0, positive⟩ _ virt

end General

open Integer.Bridge CrossingRegistration.IntegerHost
open private Placed.entry_sample from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.PlacedRoutes
open private CrossingRegistration.virtual_projection from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.EvaluatedSlot

variable {B : OracleBundle} {b : BridgeView B} {p : Placement (committedTable b)}
    (front : IntegerLayout p) (fit : BridgeShape p) (pointer : ℕ → ℕ)
    (route : Straddle.Family → ℕ → ℕ) (cov : Coverage b) (xs : Selections p.frame)

/-- Take the route selected by the committed records. Each crossing then reads the cycle of
its rank, and both of its words come from the placed RAM scan. -/
theorem routed (d : B.Data)
    (live : ∀ f j, j < (p.frame.census f).live →
      route f j = ((Placed.table p d f).row j).cycle) :
    let h := (CoveredCycles.joined front fit pointer route cov xs).toJoinHost
    let src := (CoveredCycles.integer front fit pointer route cov xs).checked
    CrossingRegistration.Route src d ∧
      ∀ c ∈ h.registered.crossings, c.ramSources = Placed.ram p b.bytecode := by
  intro h src
  let s := Placed.fixed p b.bytecode route
  have sample (c : Join.CrossingGather B) (mem : c ∈ h.registered.crossings) :
      ∃ f, ∃ x : Sample p.frame f, c = x.gather s := by
    change c ∈ (xs.load.entry s).toList ++ (xs.store.entry s).toList at mem
    rcases List.mem_append.mp mem with lo | st
    · exact Placed.entry_sample xs.load s lo
    · exact Placed.entry_sample xs.store s st
  constructor
  · intro c mem j hj
    obtain ⟨f, x, rfl⟩ := sample c mem
    exact live f j hj
  · intro c mem
    obtain ⟨_, _, rfl⟩ := sample c mem
    rfl

/-- The reported port equals the honest port fields. The premises give the routing of every
crossing through the placed RAM sources and the statement and scale of the cycle output. They
also give the ranks, one-hot digits and folded reads. The proof applies the memory projection to
the same virtual output used by the native input. M's entire list is the trace-only prefix. -/
theorem port_claim (d : B.Data)
    (pack : VirtualOutput ⟨b.logT⟩ (families p.frame).exitShape =
      CoveredCycles.Result front pointer route cov xs)
    (v : VirtualOutput ⟨b.logT⟩ (families p.frame).exitShape) :
    let h := (CoveredCycles.joined front fit pointer route cov xs).toJoinHost
    let src := (CoveredCycles.integer front fit pointer route cov xs).checked
    let g := portGeometry p.frame
    ∀ y : CycleResult h src.links p,
    (∀ c ∈ h.registered.crossings, c.ramSources = Placed.ram p b.bytecode) →
    y.after.output.linked.statement = cast pack v →
    h.native.view (cast pack v) = Join.cycleInput b.admitted v.toOutput →
    (h.crossingPrefix y.after).map (fun e => (e.ram, e.alpha)) =
      h.registered.ram.map (fun g => (g, v.alpha)) →
    LiveRanks src d →
    (∀ j, ∀ c ∈ Protocol.Layout.bytecodeChunks b.admitted.widths ++
      Protocol.Layout.ramChunks b.admitted.widths,
      Protocol.Tables.OneHot (src.trace d j) c.1 c.2) →
    FoldedReadsHold (readConfig b.bytecode)
      (readHooks (geometry := g) b.bytecode ((Crossings.fromRouter y.after).sources src.records))
      (src.trace d) d (y.reads b.bytecode).toInput.p (fun _ => (slotTarget g y.fields).getD 0) →
    v.port = honestPortFields b.logT h.registered.gathers h.exit v.alpha v.prefixPoint d := by
  intro h src g y placed wire input scale ranks chunks folded
  let weights := gatherWeight b.registration b.live cov.membershipPoint cov.coefficients
  let pre := mGathers b weights cov.gatherValues pointer
  obtain ⟨present, pairs⟩ := CoveredCycles.registration front pointer route cov xs
  have prefixEq : Join.prefixOf h.registered.gathers
      (h.slots y.after.output.linked.statement) = some v := by
    rw [wire]
    exact (CrossingRegistration.virtual_projection _ present pack v).2
  have slots : h.native.batch.outputSlotPoint (h.nativeOut y.after.output) =
      v.claims.slotPoint := by
    rw [(src.output_points y.after.output).1, wire]
    exact congrArg (fun u : Input b.admitted => u.slotPoint) input
  refine ports src y d placed pre pairs ?_ v prefixEq slots scale ranks
    chunks folded
  intro gather hg z hz
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
  obtain rfl := List.mem_singleton.mp hz
  rfl

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.MemberRam
