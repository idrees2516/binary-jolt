import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Defs.Epoch1.Error
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.BytecodeRows
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.OpeningRows
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.MemoryBudget
import BinaryJoltQed.Piop.Composition.Proofs.Registration
import BinaryJoltQed.Piop.Ledger.Proofs.Epoch1.Identifiers

/-!
# Projecting the reserved ledger through the joint host

The reservation adds a record member to the bytecode batch. Its degrees participate in
the tail-aligned maximum before any rows are projected. In the later cycle reduction
all family coefficients share the native draw. Only their separate rows therefore disappear.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.JoinRows

open Interactive Interaction Ledger Ledger.Epoch1 Integer.Bridge
open CrossingRegistration.AdmittedShape (Auxiliary bridgeOf)
open PublicRows (rows_append rows_nodes)
open Hosted (degreeSchedule)
open Reduce.Ports.Epoch1 (crossingShapes)
open BytecodeRows (geo width native)
open Commitment (reader)
open private ReplayShape.Within ReplayShape.draw_tag
  ReplayShape.frontOrder ReplayShape.front_within ReplayShape.outer_block
  ReplayShape.slot_block ReplayShape.cycle_block ReplayShape.read_block
  ReplayShape.image_block ReplayShape.value_block ReplayShape.bytecode_block
  ReplayShape.opening_block from BinaryJoltQed.Piop.Ledger.Proofs.Epoch1.Identifiers
open private PublicRows.linear PublicRows.exit_rows from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.PublicRows
open private ReductionRows.round_rows from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.ReductionRows
open private BytecodeRows.batch_rows BytecodeRows.round_rows from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.BytecodeRows
open private hosted_degrees_eq from BinaryJoltQed.Piop.Ledger.Proofs.Ports

local notation "replay" => CrossingRegistration.AdmittedShape.replay
local notation "rows" => PublicRows.rows

/-- A site bound for a block of events also bounds every charged draw in it.
Round identifiers never select family coefficients. -/
private theorem unchanged {es : List Event} {ss : List Site}
    (tags : ReplayShape.Within true es ss) (absent : ∀ f, Site.familyGammas f ∉ ss) :
    (es.flatMap Event.nodes).filter (fun n => !familyCoefficientRow n) = es.flatMap Event.nodes := by
  apply List.filter_eq_self.mpr
  rintro ⟨id, price⟩ h
  obtain ⟨e, he, hit⟩ := List.mem_flatMap.mp h
  cases id with
  | round => rfl
  | draw site j =>
    have tag := ReplayShape.draw_tag (s := site) (i := j) (List.mem_map.mpr ⟨_, hit, rfl⟩)
    have inside : site ∈ ss := List.Sublist.subset tags (List.mem_filterMap.mpr ⟨e, he, tag⟩)
    cases site <;> try rfl
    exact (absent _ inside).elim

/-- Family groups can have zero coordinates. Whether the ledger records a draw or
skips it, that group occupies no position after compression. -/
private theorem erase_groups (groups : List (FamilyGroup × ℕ × ℕ)) :
    ((groups.flatMap fun (f, t, d) =>
      draw (.familyGammas f) .plain [group (.linear (t + d)) 0]).flatMap Event.nodes).filter
        (fun n => !familyCoefficientRow n) = [] := by
  induction groups with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨f, t, d⟩ := x
    rw [List.flatMap_cons, List.flatMap_append, List.filter_append, ih, List.append_nil]
    by_cases zero : t + d = 0
    · simp [draw, fieldDraw, zero, group, GroupKind.len, coordinates]
    · change ((plainLinear (.familyGammas f) (t + d)).flatMap Event.nodes).filter _ = []
      rw [← rows_nodes, PublicRows.linear _ _ (Nat.pos_of_ne_zero zero)]
      rfl

/-- The reduction starts with exactly two charged vectors and then the scalar
rounds. Their degree is the native maximum even in the presence of a family. -/
private theorem reduction (r : ReplayShape) (time : 0 < r.logT) :
    (r.reductionEvents.flatMap Event.nodes).filter (fun n => !familyCoefficientRow n) =
      RowBlocks.nativeRow :: RowBlocks.batchRow ::
        PublicRows.roundNodes .reduction r.logT r.reduceDegree := by
  have pos : 0 < r.reduceChallenges := by unfold ReplayShape.reduceChallenges; omega
  have mix : 0 < 4 + (ReductionRows.members r).length := by omega
  have keep : (PublicRows.roundNodes .reduction r.logT r.reduceDegree).filter
      (fun n => !familyCoefficientRow n) = PublicRows.roundNodes .reduction r.logT r.reduceDegree := by
    apply List.filter_eq_self.mpr
    intro n h
    obtain ⟨⟨d, j⟩, _, rfl⟩ := List.mem_map.mp h
    rfl
  change ((plainLinear (.challenges .reduction) r.reduceChallenges ++
    r.familyGroups.flatMap (fun (f, t, d) =>
      draw (.familyGammas f) .plain [group (.linear (t + d)) 0]) ++
    plainLinear (.batching .reduction) (4 + (ReductionRows.members r).length) ++
    sumcheck (ReductionRows.roundWindow r) ++ r.exit .reduction).flatMap Event.nodes).filter _ = _
  simp only [List.flatMap_append, List.filter_append, erase_groups, List.append_nil]
  simp only [← rows_nodes,
    PublicRows.linear _ _ pos, PublicRows.linear _ _ mix, ReductionRows.round_rows r time,
    PublicRows.exit_rows, List.map_nil, List.filter_nil, List.append_nil]
  simpa [PublicRows.roundRows, familyCoefficientRow, RowBlocks.nativeRow, RowBlocks.batchRow]
    using keep

variable {s : Spec.Epoch1.Shape} (i : Spec.Epoch1.Instance s) (a : Auxiliary)

/-- The reserved ledger lists the replay events in order. The reserved nodes of a shape
are the nodes of the replay events, block by block. Every site except the reduction keeps its
order and prices. The reduction block appears as the native row, the batching row and its
rounds. The statement holds for every instance `i` and every auxiliary geometry `a`. -/
theorem reservedNodes_eq_events :
    let r := replay i a
    reservedNodes s = r.frontEvents.flatMap Event.nodes ++ r.outerEvents.flatMap Event.nodes ++
      r.slotEvents.flatMap Event.nodes ++ r.cycleEvents.flatMap Event.nodes ++
      r.readEvents.flatMap Event.nodes ++ r.imageEvents.flatMap Event.nodes ++
      r.valueEvents.flatMap Event.nodes ++ r.bytecodeEvents.flatMap Event.nodes ++
      (RowBlocks.nativeRow :: RowBlocks.batchRow ::
        PublicRows.roundNodes .reduction r.logT r.reduceDegree) ++
      r.openingEvents.flatMap Event.nodes := by
  intro r
  obtain ⟨n, h⟩ := ReplayShape.front_within r true
  have front := unchanged h (by intro f; simp [ReplayShape.frontOrder])
  have outer := unchanged (ReplayShape.outer_block r true) (by intro f; simp)
  have slots := unchanged (ReplayShape.slot_block r true) (by intro f; simp)
  have cycles := unchanged (ReplayShape.cycle_block r true) (by intro f; simp)
  have read := unchanged (ReplayShape.read_block r true) (by intro f; simp)
  have image := unchanged (ReplayShape.image_block r true) (by intro f; simp)
  have value := unchanged (ReplayShape.value_block r true) (by intro f; simp)
  have bytecode := unchanged (ReplayShape.bytecode_block r true) (by intro f; simp)
  have opening := unchanged (ReplayShape.opening_block r true) (by intro f; simp)
  rw [reservedNodes, Configured.publicNodes_eq i a, PublicLedger.nodes_split]
  change (r.frontEvents.flatMap Event.nodes ++ (PublicLedger.body r).flatMap Event.nodes).filter _ = _
  simp only [PublicLedger.body, List.flatMap_append, List.filter_append, front, outer, slots,
    cycles, read, image, value, bytecode, reduction r i.dimensions.hTrace.1, opening,
    List.append_assoc]

/-- The Advice coefficient is enabled exactly by the configuration on this reader. -/
private theorem native_width : (replay i a).bytecodeChallenges = width i := by
  have scope := i.scope
  simp only [Bytecode.Configuration.InScope, Bool.and_eq_true, Bool.not_eq_true'] at scope
  have gf : (replay i a).xgf128 = false := scope.1.1.2
  have cl : (replay i a).zbc = false := scope.1.1.1
  have adv : s.configuration.adv = s.configuration.m := by
    simp [Bytecode.Configuration.adv_eq, scope.1.1.1, scope.1.1.2, scope.1.2, scope.2]
  have occ : (!(replay i a).crossings.isEmpty) =
      ((portGeometry i.frame).occupied .load || (portGeometry i.frame).occupied .store) := by
    rw [BytecodeRows.crossings, List.isEmpty_map]
    exact BytecodeRows.active (geo i)
  rw [ReplayShape.bytecodeChallenges, (CrossingRegistration.AdmittedShape.occupancy i a).1,
    gf, cl, occ, width, TailShape.bytecodeDraws i, adv]
  simp

/-- The first hosted member uses every record digit, including the digits without
a mirror. The remaining members are the two families in header order. -/
private theorem member_degrees (w : RecordWindows)
    (occupied : (replay i a).reserved = some (bridgeOf w)) :
    (replay i a).bytecodeMembers =
      (w.member :: crossingShapes (geo i)).map fun m => List.ofFn m.degrees := by
  have products : (replay i a).products = [] := rfl
  rw [ReplayShape.bytecodeMembers, occupied, products, BytecodeRows.crossings, List.flatMap_map,
    crossingShapes, List.map_cons, List.map_flatMap]
  simp only [Option.toList_some, List.map_cons, List.map_nil, List.flatMap_nil,
    List.append_nil, List.cons_append, List.nil_append]
  congr 1
  · simp [BridgePlan.degrees, bridgeOf, RecordWindows.member, List.ofFn_const]
  · apply List.flatMap_congr
    intro f _
    exact BytecodeRows.family_members i a f

/-- The price at every address round includes the leading record member, aligned to
the end of the joint window like every other hosted member. -/
private theorem bytecode (w : RecordWindows)
    (occupied : (replay i a).reserved = some (bridgeOf w)) :
    rows (replay i a).bytecodeEvents = BytecodeRows.front (width i) ::
      (BytecodeRows.lateRows (geo i) ++ BytecodeRows.hostRows (native i)
        (w.member :: crossingShapes (geo i))) := by
  have products : (replay i a).products = [] := rfl
  have publicMode : (replay i a).committed = false := rfl
  have pos : 0 < width i := Nat.add_pos_left (by decide : 0 < 17) _
  have deg : hostedDegrees (replay i a).logKBytecode 2 (replay i a).bytecodeMembers =
      List.ofFn (degreeSchedule (native i) (w.member :: crossingShapes (geo i))) := by
    have bits : (native i).rounds = (replay i a).logKBytecode :=
      (TailShape.readerDimensions i).2.2.2.1
    rw [member_degrees i a w occupied, ← bits]
    exact (hosted_degrees_eq (native i) (w.member :: crossingShapes (geo i)) 2
      (fun _ => rfl)).symm
  rw [ReplayShape.bytecodeEvents, publicMode, products, native_width i a]
  simp only [Bool.false_eq_true, ↓reduceIte, List.flatMap_nil, rows_append,
    PublicRows.linear (.challenges .bytecode) (width i) pos, BytecodeRows.late_rows,
    BytecodeRows.batch_rows, BytecodeRows.round_rows, PublicRows.exit_rows]
  rw [deg, member_degrees i a w occupied, List.length_map]
  simp only [show rows [.check .publicHalt] = [] by rfl, show rows [] = [] by rfl,
    List.append_nil, List.nil_append, List.append_assoc, List.cons_append]
  rfl

open private group_length pointer_losses from BinaryJoltQed.Piop.Ledger.Proofs.Statements

/-- All pointer coordinates and the separate read fold share a single receiver. -/
private theorem pointer_draw (b : BridgePlan) (sources : 0 < b.sourceCount)
    (mirrors : 0 < mirrorDraws b.widths) (shared : List (Subdraw × ℕ)) :
    (draw .pointerCertificate (.phase 1) [b.sharedGroups] shared).flatMap Event.nodes =
      [⟨.draw .pointerCertificate 0, .binary (b.logRecords + 3)⟩] := by
  have hc : coordinates b.sharedGroups = b.sourceCount + 1 + b.logRecords +
      mirrorDraws b.widths + b.readCount := by
    simp only [coordinates, BridgePlan.sharedGroups, BridgePlan.pointerGroups,
      List.map_append, List.sum_append, group_length]
    rfl
  have pos : coordinates b.sharedGroups ≠ 0 := by rw [hc]; omega
  simp [draw, fieldDraw, pos, Event.nodes, Squeeze.nodes, Guard.priced, Field.price,
    (pointer_losses sources.ne' mirrors.ne').2]

private theorem bridgeOf_sourceCount (w : RecordWindows) :
    (bridgeOf w).sourceCount = w.sources := rfl

private theorem bridgeOf_widths (w : RecordWindows) : (bridgeOf w).widths = w.widths := rfl

/-- After the crossing weights there is exactly one more charged vector before
memory, also for a reservation with no live records. -/
private theorem cycle_tail (w : RecordWindows)
    (occupied : (replay i a).reserved = some (bridgeOf w)) :
    let r := replay i a
    r.cycleEvents.flatMap Event.nodes = (checkedCycleEvents r).flatMap Event.nodes ++
      [⟨.draw .pointerCertificate 0, .binary (w.logRecords + 3)⟩] := by
  intro r
  have pos : 0 < Full.Epoch1.familyCapacity s.records .integerM := by
    by_contra! hn
    have absent := (CrossingRegistration.AdmittedShape.unreserved i a
      (Nat.eq_zero_of_le_zero hn)).2.2.2.2.1
    rw [absent] at occupied
    contradiction
  obtain ⟨_, p, b, _, _, _, _, _, _, hr, _, _, _, sources, mirrors⟩ :=
    CrossingRegistration.AdmittedShape.reserved i a pos
  have eq := Option.some.inj (hr.symm.trans occupied)
  have src : 0 < (bridgeOf w).sourceCount := by
    rw [← eq, bridgeOf_sourceCount]
    exact sources
  have mir : 0 < mirrorDraws (bridgeOf w).widths := by
    rw [← eq, bridgeOf_widths]
    exact mirrors
  have products : r.products = [] := rfl
  have res : r.reserved = some (bridgeOf w) := occupied
  simp only [ReplayShape.cycleEvents, products, res, checkedCycleEvents, cycleBatchEvents,
    Option.toList_some, List.flatMap_nil, List.flatMap_cons, List.flatMap_append,
    pointer_draw (bridgeOf w) src mir, Event.nodes, List.nil_append, List.append_nil,
    List.append_assoc]
  rfl

/-- A reservation always contributes family tensors. Thus the opening is deferred
precisely when the committed sheet count exceeds the trace sheet count. -/
private theorem opening (w : RecordWindows)
    (occupied : (replay i a).reserved = some (bridgeOf w)) :
    let view := ReductionRows.view i
    rows (replay i a).openingEvents = OpeningRows.window view view.grows := by
  intro view
  have nativeSheets : (replay i a).logSheets = 0 := by
    change s.placement.nativeLogSheets s.logKBytecode s.logKRam.toNat = 0
    apply Nat.eq_zero_of_le_zero
    apply Nat.clog_le_of_le_pow
    have fits : Protocol.Layout.Admissible (s.placement.widths s.logKBytecode s.logKRam.toNat) :=
      i.placement.2.1.2.1
    unfold Protocol.Layout.Admissible Protocol.Layout.width at fits
    omega
  have growth : (replay i a).grows = view.grows := by
    rw [ReplayShape.grows, ReplayShape.familyReduction, occupied, nativeSheets]
    rfl
  obtain ⟨cols, wid, depth⟩ := OpeningRows.dimensions i a
  rw [OpeningRows.event_split, OpeningRows.window, growth, cols, wid, depth]

/-- The public cut after slots starts at the cycle batch. The remaining rows are
in the order consumed by preparation, memory, the joint host and the final opening. -/
theorem reserved_rows_after_slots {B : OracleBundle} (v : BridgeView B) (c : PointerCertificateView v)
    (endpoints : Integer.MEndpoints)
    (occupied : (replay i a).reserved = some (bridgeOf
      (registeredWindows v (Integer.Bridge.readPlan v) endpoints))) :
    let r := replay i a
    let view := ReductionRows.view i
    let host := BytecodeRows.front (width i) :: (BytecodeRows.lateRows (geo i) ++
      BytecodeRows.hostRows (native i) (recordShape v c :: crossingShapes (geo i)))
    let rest := RowBlocks.nativeRow :: RowBlocks.batchRow ::
      (PublicRows.roundNodes .reduction r.logT r.reduceDegree ++
        (OpeningRows.window view view.grows).map Prod.snd)
    reservedNodes s = (r.frontEvents ++ r.outerEvents).flatMap Event.nodes ++
      (rows r.slotEvents).map Prod.snd ++ (checkedCycleEvents r).flatMap Event.nodes ++
      (⟨.draw .pointerCertificate 0, .binary (v.logRecords + 3)⟩ ::
        ((rows r.readEvents).map Prod.snd ++ ((rows r.valueEvents).map Prod.snd ++
          (host.map Prod.snd ++ rest)))) := by
  intro r view host rest
  let w := registeredWindows v (Integer.Bridge.readPlan v) endpoints
  have address : rows (replay i a).bytecodeEvents = host := by
    unfold host
    rw [record_window v c (Integer.Bridge.readPlan v) endpoints]
    exact bytecode i a w occupied
  rw [reservedNodes_eq_events i a, cycle_tail i a w occupied, MemoryBudget.image_empty,
    ← rows_nodes (replay i a).bytecodeEvents, address, ← rows_nodes (replay i a).openingEvents,
    opening i a w occupied]
  simp only [r, view, rest, rows_nodes, List.flatMap_append, List.flatMap_nil,
    List.append_nil, List.append_assoc, List.cons_append, List.nil_append]
  rfl

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.JoinRows
