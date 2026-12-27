import BinaryJoltQed.Piop.Composition.Proofs.Honest.Coverage
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Packing

/-!
# The registered pointer on the honest epoch-1 commitment

The live ranks select the cycles decoded by the arithmetic stage. A rank past
the live prefix has only digit zero, whether it lies inside the reservation or
outside the packed rectangles.
-/

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalBridge

open Interactive Integer Integer.Records Integer.Bridge Verifier.Transcript Rv64i
open private matched_digits trace_reads outside_pointer from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Bridge
open private pointerRects packedSpan from BinaryJoltQed.Piop.Integer.Records.Proofs.Committed
open private rank_lookup record_rank rank_none from BinaryJoltQed.Piop.Integer.Records.Proofs.Bridge
open private HonestPlacement.entry_eq from BinaryJoltQed.Piop.Integer.Proofs.Placement
open private MachineProofs.packed_record from BinaryJoltQed.Piop.Integer.Bridge.Proofs.CommittedFront
open private pointer_of_points from BinaryJoltQed.Piop.Composition.Proofs.Honest.Packed
open private Admission.shared_tiles from BinaryJoltQed.Piop.Integer.Records.Proofs.Admission.Plan
open private LocalPacking.counts LocalPacking.pointer_bit LocalPacking.rank_entry
  LocalPacking.rank_bound LocalPacking.points_to from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Packing

variable {B : OracleBundle} (u : FrontPacking) (v : u.ReaderValid)

/-- The selected host reads the arithmetic digits through its projection of
the original sheets, on either branch of the sparse protocol. -/
private theorem reads {a : u.Arithmetic}
    {queries : FrontOracles B (u.front v a).stage} (host : u.Host v a queries)
    {s : Spec.Epoch1.Shape} {i : Spec.Epoch1.Instance s}
    (selected : FrontPacking.Selected i host) :
    u.packing.placement.ReadsDigits queries.original.f host.bridge := by
  let p := u.packing.placement
  have positive : 0 < p.ranks := by
    rw [Records.RecordPlacement.ranks]
    split
    · exact Nat.two_pow_pos _
    · change 0 < (MOpcode.all.map u.layout.geometry.integerCapacity).sum
      rw [u.layout.reservation]
      exact u.layout.admitted.reserved
  have height := host.bridge.registration.placement.height.trans
    (congrArg (Nat.clog 2) host.commitment.ranks)
  refine matched_digits p (u.admitted v) positive queries.original.f host.bridge.pointer
    host.commitment.traceLength height ?_ ?_ ?_ selected.flat
  · rw [host.digits, Records.RecordPlacement.pointerWidths,
      show p.logT = u.frame.logT from u.time]
    rfl
  · exact host.placed.sheets.trans ((congrArg
      (fun f : Spec.Epoch1.PlacedHeader => f.placement.logSheets) host.same).trans u.sheets.symm)
  · rw [host.rectangles]
    simp only [bridgeSpans, FrontPacking.physical, pointerRects, spans, List.drop_drop, List.map_map]
    rfl

variable (table : Fin (2 ^ u.frame.logT) → Fin 256 → Bool)
    (rs : List StraddleRecord) (ms : List Constraints.Run.MRecord)
    {w : u.packing.placement.Witness} (placed : HEq w (u.frame.placeRecords table rs ms))
    (lengths : ∀ op, (ms.filter fun r => r.op = op).length = u.layout.layout.counts op)
    (bounded : ∀ record ∈ ms, record.cycle < 2 ^ u.layout.logT)

include v placed lengths bounded in
/-- The class-local decoder and the stored indicators agree at each live rank. -/
private theorem live_pointer (rank : ℕ)
    (active : rank < (packedPlan u.packing).liveRecords)
    (bound : ∀ op, u.layout.layout.counts op < 2 ^ 32) :
    ∃ cycle, (packedPlan u.packing).rankCycle w rank = some cycle ∧
      u.packing.placement.PointsTo w rank cycle := by
  let p := u.packing.placement
  let plan := packedPlan u.packing
  have census : p.counts = plan.layout.counts := funext fun op => u.live op
  have present : p.atRank rank ≠ none := by
    rw [ne_eq, rank_none, census]
    exact not_le.mpr active
  obtain ⟨⟨op, i⟩, lookup⟩ := Option.ne_none_iff_exists'.mp present
  obtain ⟨hi, index⟩ := record_rank p lookup
  have atRank : plan.rankRecord rank = some (op, i) := by
    rw [Records.RecordPlacement.atRank, census, canonicalTiles_eq_recordTiles plan.layout.counts bound] at lookup
    exact lookup
  have localBound : i < plan.layout.counts op := hi.trans_eq (u.live op)
  have found := List.getElem?_eq_getElem (localBound.trans_eq (lengths op).symm)
  have member := (List.mem_filter.mp (List.mem_of_getElem? found)).1
  have points := LocalPacking.points_to u table rs ms placed
    (LocalPacking.rank_entry u hi) found (bounded _ member)
  have indicated : ∃ c, p.PointsTo w (p.recordRanks op i).1 c := ⟨_, points⟩
  obtain ⟨chosen, valid⟩ := indicated
  have unique := pointer_of_points (p := p) (u.admitted v) w op i
    chosen (LocalPacking.rank_bound u (LocalPacking.rank_entry u hi)) valid
  have decoded : (plan.decoded w op)[i]? = some (packedRecord u.packing w op i) :=
    MachineProofs.packed_record u.packing w op i localBound
  refine ⟨p.pointer w op i, ?_, ?_⟩
  · have fits : (u.packing.placement.pointer w op i).val < 2 ^ plan.logT :=
      (p.pointer w op i).isLt
    change plan.rankCycle w rank = _
    simp [ConfiguredLayout.rankCycle, atRank, decoded, packedRecord, p, fits]
    exact congrArg some (Fin.ext rfl)
  · rw [unique]
    rw [index] at valid
    exact valid

include placed in
/-- The writer puts zero at every allocated but unused pointer. -/
private theorem unused_pointer (rank : ℕ)
    (unused : (MOpcode.all.map u.packing.placement.counts).sum ≤ rank) :
    u.packing.placement.PointsTo w rank ⟨0, Nat.two_pow_pos _⟩ := by
  let p := u.packing.placement
  have absent : u.frame.integerRanks[rank]? = none := by
    have miss := (rank_none p rank).mpr unused
    rw [rank_lookup] at miss
    rw [Spec.Epoch1.PlacedHeader.integerRanks, Admission.shared_tiles, ← LocalPacking.counts u]
    exact miss
  intro digit value lo hi
  have zero : p.pointerBit w rank digit value = false := by
    by_cases allocated : rank < p.ranks
    · rw [LocalPacking.pointer_bit u table rs ms placed rank allocated digit value lo hi]
      simp [Spec.Epoch1.PlacedHeader.recordBit, absent]
    · exact outside_pointer p _ rank allocated digit value
  rw [zero]
  simp [show 0 ≠ value by omega]

include v lengths bounded in
/-- Pointer placement and one-hotness hold for any endpoint order on the same cells. -/
private theorem placement {view : BridgeView B} {read : B.Data → u.packing.placement.Witness}
    (same : u.packing.placement.SameCommitment read view)
    (digits : u.packing.placement.ReadsDigits read view) (data : B.Data)
    (written : HEq (read data) (u.frame.placeRecords table rs ms)) :
    (packedPlan u.packing).placedBridge (read data) view data ∧
      view.pointer.OneHot view.live data := by
  let plan := packedPlan u.packing
  have census : view.registration.placement.counts = plan.layout.counts :=
    same.counts.trans (funext fun op => u.live op)
  have tiles := view.registration.placement.admitted
  rw [census] at tiles
  have order := tiles.2.2.2.trans (canonicalTiles_eq_recordTiles _ tiles.1)
  have live := fun rank active => live_pointer u v table rs ms written lengths bounded rank active tiles.1
  have count : view.live = plan.liveRecords := by
    rw [view.live_eq, census]
    rfl
  constructor
  · refine ⟨same.traceLength, same.widths, same.configuration, same.publicRows, ?_,
      census, order, ?_, ?_⟩
    · intro cycle column _
      exact trace_reads same.traceLength (same.trace data) cycle column
    · rw [same.ranks]
      dsimp only [Records.RecordPlacement.ranks]
      split
      · exact Or.inr rfl
      · exact Or.inl rfl
    · intro rank cycle active target
      obtain ⟨c, found, points⟩ := live rank active
      obtain rfl := Option.some.inj (found.symm.trans target)
      exact digits data rank _ points
  intro rank digit
  by_cases active : rank.val < view.live
  · obtain ⟨cycle, _, points⟩ := live rank (active.trans_eq count)
    have stored := digits data rank cycle points digit
    let value : Fin (2 ^ view.pointer.width digit) :=
      ⟨cycle.val / 2 ^ view.pointer.start digit % 2 ^ view.pointer.width digit,
        Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    exact ⟨value, fun h => False.elim (not_le.mpr active h),
      fun y => HonestPlacement.entry_eq _ value y stored⟩
  · have unused := not_lt.mp active
    rw [view.live_eq, same.counts] at unused
    have stored := digits data rank _ (unused_pointer u table rs ms written rank unused) digit
    exact ⟨⟨0, Nat.two_pow_pos _⟩, fun _ => rfl,
      fun y => HonestPlacement.entry_eq _ ⟨0, Nat.two_pow_pos _⟩ y (by
        intro i
        rw [stored]
        simp)⟩

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalBridge
