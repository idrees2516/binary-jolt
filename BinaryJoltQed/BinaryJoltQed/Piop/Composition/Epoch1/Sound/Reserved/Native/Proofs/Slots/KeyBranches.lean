import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Slots.Member.Window

/-!
# The branches of the reserved key callback

The slot callback of the reserved wire runs the cycle batch and then the memory suffix. The key
callback follows the branches of `MemberWindow.callback_recovers_output`. A bad digit or a bad
cycle is rejected for every state. On a valid datum with mismatched keys at a read-only
reservation, the cycle batch is tested at a corrected opening, again for every state. On the
remaining valid branch the memory suffix proves the live post condition of the cycle batch.

## Main results

* `bad_digits`: a datum with a bad digit chunk is rejected for every state.
* `bad_cycle`: a datum with a bad cycle pointer is rejected for every state.
* `mismatch`: a read-only reservation with mismatched keys is rejected for every state.
* `live_suffix`: on a valid datum the memory suffix proves the live post condition.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedNative.SlotKeyBranches

open Interactive Interaction PFunctor Hosted Verifier Verifier.Transcript Router.Cycles
open Integer.Bridge CrossingRegistration CrossingRegistration.IntegerHost ReservedExtraction
open Ledger Ledger.Epoch1
open Commitment (reader)
open Router.Slots (Checked)
open Router.Slots.Virtual (VirtualOutput)
open PathBudget (atNode)
open private ReservedExtraction.MemberWindow.priced from
  BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Slots.Member.Window

local notation "replay" => CrossingRegistration.AdmittedShape.replay
local notation "rows" => PublicRows.rows

variable {s : Spec.Epoch1.Shape} (i : Spec.Epoch1.Instance s) (a : AdmittedShape.Auxiliary)
    {B : OracleBundle} {v : BridgeView B} {p : Placement (committedTable v)}
    (front : IntegerLayout p) (fit : BridgeShape p)
    (frame : p.frame = i.frame) (admitted : v.admitted = (reader i).admitted)
    (pointer : ℕ → ℕ) (route : Straddle.Family → ℕ → ℕ) (cov : Coverage v)
    (c : PointerCertificateView v) (access : FrontAccess front) (seed d : B.Data)
    (xs : Selections p.frame)
    (occupied : (replay i a).reserved = some (AdmittedShape.bridgeOf
      (registeredWindows v (Integer.Bridge.readPlan v) front.front.endpoints)))

include frame admitted occupied in
/-- **A bad digit chunk is rejected up to the per-round error.** Some bytecode or RAM chunk of
the trace is not one-hot. The run then tests any assertion `S`. Whatever `S` is, the verifier
accepts with at most the round errors of the listed rounds. The cycle batch tests the digits,
and the memory suffix proves the post condition of that test. -/
theorem bad_digits (out : CoveredCycles.Result front pointer route cov xs) (S : Prop)
    (digits : ¬ ∀ j, ∀ k ∈ Protocol.Layout.bytecodeChunks v.admitted.widths ++
      Protocol.Layout.ramChunks v.admitted.widths,
      Protocol.Tables.OneHot ((CoveredCycles.integer front fit pointer route cov xs).checked.trace
        d j) k.1 k.2) :
    let r := replay i a
    let pre := (r.frontEvents ++ r.outerEvents).flatMap Event.nodes ++
      (rows r.slotEvents).map Prod.snd
    letI : Choreo.HasUniformChallenges (CoveredCycles.localTail front).spec :=
      ⟨(CoveredCycles.localTail front).uniform⟩
    Checked (CoveredCycles.run front fit pointer route cov c access seed xs out) d S
      (fun _ _ => True)
      (atNode (CoveredCycles.localTail front).uniform ((reservedNodes s).drop pre.length)) := by
  intro r pre
  let m := CoveredCycles.joined front fit pointer route cov xs
  let src := CoveredCycles.integer front fit pointer route cov xs
  let q := CoveredCycles.remaining front
  let _ : Choreo.HasUniformChallenges q.spec := ⟨q.uniform⟩
  let _ : Choreo.HasUniformChallenges (CoveredCycles.localTail front).spec :=
    ⟨(CoveredCycles.localTail front).uniform⟩
  have dims : CycleDimensions m.toJoinHost r :=
    AdmittedShape.cycle_dimensions (oracles := cycleOracles v) i a p frame (fromM front pointer cov)
      (Placed.fixed p v.bytecode route) xs (IntegerHost.parts front pointer route cov xs) rfl
  have cut := JoinRows.reserved_rows_after_slots i a v c front.front.endpoints occupied
  dsimp only at cut
  rw [List.append_assoc _ ((checkedCycleEvents r).flatMap Event.nodes)] at cut
  rw [cut, List.drop_left]
  let runs := CoveredCycles.remaining_follows front fit pointer route cov c access seed xs
  have first := MemberDigits.bad_run src.checked r out d digits
  rw [src.checked.cycle_weight_error_eq dims] at first
  rw [← cycleRows_nodes]
  refine Checked.weaken (checked_split_at_batch (b := q.spec)
    (wire := (CoveredCycles.localTail front).spec) (src.checked.run out)
    src.checked.checkedPhases (withInteger m src c front access) runs
    (CoveredCycles.follows front fit pointer route cov c access seed xs out) d _ _
    (fun w => PathBudget.atNode_prepend_binary q.uniform w (src.checked.run_prices dims) _)
    first ?_) False.elim (fun _ _ ok => ok)
  intro tr y _
  have same : y.2.2 = d := CrossingRegistration.cycle_run_keeps_data src.checked out d tr
  rw [same]
  refine ReservedExtraction.MemberWindow.priced i a front fit frame admitted m src y.2.1 c access
    d _ (wire := q.spec) (runs y.2.1) ?_
  intro rs vs rd val readPrice _
  exact MemberDigits.digit_suffix m src y.2.1 c front access d rs vs rd val readPrice
    (wire := q.spec) (runs y.2.1)

include frame admitted occupied in
/-- **A bad cycle pointer is rejected up to the per-round error.** Some cycle pointer is
invalid. The run then tests any assertion `S`. Whatever `S` is, the verifier accepts with at
most the round errors of the listed rounds. The cycle batch tests the pointer, and the late
suffix proves the post condition of that test. -/
theorem bad_cycle (out : CoveredCycles.Result front pointer route cov xs) (S : Prop)
    (valid : ¬ BadCycle.Valid p d) :
    let r := replay i a
    let pre := (r.frontEvents ++ r.outerEvents).flatMap Event.nodes ++
      (rows r.slotEvents).map Prod.snd
    letI : Choreo.HasUniformChallenges (CoveredCycles.localTail front).spec :=
      ⟨(CoveredCycles.localTail front).uniform⟩
    Checked (CoveredCycles.run front fit pointer route cov c access seed xs out) d S
      (fun _ _ => True)
      (atNode (CoveredCycles.localTail front).uniform ((reservedNodes s).drop pre.length)) := by
  intro r pre
  let m := CoveredCycles.joined front fit pointer route cov xs
  let src := CoveredCycles.integer front fit pointer route cov xs
  let q := CoveredCycles.remaining front
  let _ : Choreo.HasUniformChallenges q.spec := ⟨q.uniform⟩
  let _ : Choreo.HasUniformChallenges (CoveredCycles.localTail front).spec :=
    ⟨(CoveredCycles.localTail front).uniform⟩
  have dims : CycleDimensions m.toJoinHost r :=
    AdmittedShape.cycle_dimensions (oracles := cycleOracles v) i a p frame (fromM front pointer cov)
      (Placed.fixed p v.bytecode route) xs (IntegerHost.parts front pointer route cov xs) rfl
  have cut := JoinRows.reserved_rows_after_slots i a v c front.front.endpoints occupied
  dsimp only at cut
  rw [List.append_assoc _ ((checkedCycleEvents r).flatMap Event.nodes)] at cut
  rw [cut, List.drop_left]
  let runs := CoveredCycles.remaining_follows front fit pointer route cov c access seed xs
  have first := MemberBadCycle.bad_cycle_run src.checked dims out d valid
  rw [src.checked.cycle_weight_error_eq dims] at first
  rw [← cycleRows_nodes]
  refine Checked.weaken (checked_split_at_batch (b := q.spec)
    (wire := (CoveredCycles.localTail front).spec) (src.checked.run out)
    src.checked.checkedPhases (withInteger m src c front access) runs
    (CoveredCycles.follows front fit pointer route cov c access seed xs out) d _ _
    (fun w => PathBudget.atNode_prepend_binary q.uniform w (src.checked.run_prices dims) _)
    first ?_) False.elim (fun _ _ ok => ok)
  intro tr y _
  have same : y.2.2 = d := CrossingRegistration.cycle_run_keeps_data src.checked out d tr
  rw [same]
  refine ReservedExtraction.MemberWindow.priced i a front fit frame admitted m src y.2.1 c access
    d _ (wire := q.spec) (runs y.2.1) ?_
  intro rs vs rd val _ _
  exact MemberBadCycle.late_suffix m src y.2.1 c front access d rs vs rd val
    (wire := q.spec) (runs y.2.1)

include frame admitted occupied in
/-- **Mismatched keys at a read-only reservation are rejected up to the per-round error.**
The store rank is zero. The load has rows in use. Some draw `z` fails key matching. The
run then tests any assertion `S`. Whatever `S` is, the verifier accepts with at most the round
errors of the listed rounds. The cycle batch is tested at a corrected opening. That opening
then fails the test of the memory suffix. -/
theorem mismatch (out : CoveredCycles.Result front pointer route cov xs) (S : Prop)
    (agree : PointersAgree v d pointer) (hot : v.pointer.OneHot v.live d)
    (parity : ParityCoverage v d)
    (live : ∀ f j, j < (p.frame.census f).live →
      route f j = ((Placed.table p d f).row j).cycle)
    (valid : BadCycle.Valid p d)
    (keys : ¬ (p.frame.ranks .store = 0 → (p.frame.census .load).live ≠ 0 →
      ∀ z, (CoveredCycles.integer front fit pointer route cov xs).checked.KeyMatching out d z)) :
    let r := replay i a
    let pre := (r.frontEvents ++ r.outerEvents).flatMap Event.nodes ++
      (rows r.slotEvents).map Prod.snd
    letI : Choreo.HasUniformChallenges (CoveredCycles.localTail front).spec :=
      ⟨(CoveredCycles.localTail front).uniform⟩
    Checked (CoveredCycles.run front fit pointer route cov c access seed xs out) d S
      (fun _ _ => True)
      (atNode (CoveredCycles.localTail front).uniform ((reservedNodes s).drop pre.length)) := by
  intro r pre
  let m := CoveredCycles.joined front fit pointer route cov xs
  let src := CoveredCycles.integer front fit pointer route cov xs
  let q := CoveredCycles.remaining front
  let _ : Choreo.HasUniformChallenges q.spec := ⟨q.uniform⟩
  let _ : Choreo.HasUniformChallenges (CoveredCycles.localTail front).spec :=
    ⟨(CoveredCycles.localTail front).uniform⟩
  have dims : CycleDimensions m.toJoinHost r :=
    AdmittedShape.cycle_dimensions (oracles := cycleOracles v) i a p frame (fromM front pointer cov)
      (Placed.fixed p v.bytecode route) xs (IntegerHost.parts front pointer route cov xs) rfl
  have cut := JoinRows.reserved_rows_after_slots i a v c front.front.endpoints occupied
  dsimp only at cut
  rw [List.append_assoc _ ((checkedCycleEvents r).flatMap Event.nodes)] at cut
  rw [cut, List.drop_left]
  let runs := CoveredCycles.remaining_follows front fit pointer route cov c access seed xs
  have noStore : p.frame.ranks .store = 0 :=
    Classical.byContradiction fun st => keys fun st' => (st st').elim
  have someLoad : (p.frame.census .load).live ≠ 0 := fun lv => keys fun _ lv' => (lv' lv).elim
  have ranks : p.frame.ranks .load ≠ 0 := fun zero => someLoad (Nat.eq_zero_of_le_zero
    ((p.frame.census_live_le_ranks .load).trans (le_of_eq zero)))
  have pack : VirtualOutput ⟨v.logT⟩ (families p.frame).exitShape =
      CoveredCycles.Result front pointer route cov xs :=
    GroupedSlots.result_eq p v.bytecode (CoveredCycles.closing front pointer route cov)
      (Or.inl ranks) xs
  obtain ⟨slot, rfl⟩ : ∃ slot, cast pack slot = out := ⟨cast pack.symm out, by simp⟩
  have unmatched : ¬ ∀ z, src.checked.KeyMatching (cast pack slot) d z :=
    fun all => keys fun _ _ => all
  have plan : Epoch1.readPlan (portGeometry p.frame) ≠ [] := by
    intro empty
    have mem : Straddle.Family.load ∈ Reduce.Ports.occupiedFamilies (portGeometry p.frame) := by
      simp [Reduce.Ports.occupiedFamilies, portGeometry, ranks]
    rw [Epoch1.readPlan, List.map_eq_nil_iff] at empty
    rw [empty] at mem
    exact List.not_mem_nil mem
  obtain ⟨scale, fixed⟩ := KeyMismatch.fixed_scale front fit pointer route cov xs
  refine KeyMismatch.resume front fit pointer route cov xs c access seed d _ pack slot r _
    (scale (cast pack slot) d) dims unmatched ?_
  intro tr y wire
  refine ReservedExtraction.MemberWindow.priced i a front fit frame admitted m src y c access d _
    (wire := q.spec) (runs y) ?_
  intro rs vs rd val readPrice valuePrice
  refine MemberRead.checked_suffix m src y c front access d rs vs rd val readPrice valuePrice
    _ valid ?_ (wire := q.spec) (runs y)
  intro view source x prep cl addr ranks point before added _ canonical _ advice evidence prepared
  obtain ⟨routed, _⟩ := MemberRam.routed front fit pointer route cov xs d live
  exact KeyMismatch.corrected_post front fit pointer route cov xs c d agree hot parity _ y cl
    (fun _ => integerColumn m y.after prep) addr.address routed ranks point before added
    canonical advice prepared (MemberRead.input_of_occupied source y d evidence plan)
    (by have e := fixed y d; rw [wire] at e; exact e)

include frame admitted in
/-- **On a valid datum the memory suffix proves `LivePost`.** The suffix tests `LivePost`.
It combines the retained cycle claims with the crossing opening and weight equations at the
sampled weights. If `LivePost` fails, the verifier accepts with at most the round errors of the
listed rows. `keys` is the key-matching condition: with zero store rank and a nonempty load,
every draw matches. Then the native write factor vanishes on the load reads. The memory suffix
then recovers the reads of the cycle batch. -/
theorem live_suffix (out : CoveredCycles.Result front pointer route cov xs)
    (agree : PointersAgree v d pointer) (hot : v.pointer.OneHot v.live d)
    (parity : ParityCoverage v d)
    (live : ∀ f j, j < (p.frame.census f).live →
      route f j = ((Placed.table p d f).row j).cycle)
    (valid : BadCycle.Valid p d)
    (digits : ∀ j, ∀ k ∈ Protocol.Layout.bytecodeChunks v.admitted.widths ++
      Protocol.Layout.ramChunks v.admitted.widths,
      Protocol.Tables.OneHot ((CoveredCycles.integer front fit pointer route cov xs).checked.trace
        d j) k.1 k.2)
    (keys : p.frame.ranks .store = 0 → (p.frame.census .load).live ≠ 0 →
      ∀ z, (CoveredCycles.integer front fit pointer route cov xs).checked.KeyMatching out d z)
    (y : CycleResult (CoveredCycles.joined front fit pointer route cov xs).toJoinHost
      (CoveredCycles.integer front fit pointer route cov xs).checked.links p) :
    let m := CoveredCycles.joined front fit pointer route cov xs
    let src := CoveredCycles.integer front fit pointer route cov xs
    let q := CoveredCycles.remaining front
    let r := replay i a
    letI : Choreo.HasUniformChallenges q.spec := ⟨q.uniform⟩
    let view := ReductionRows.view i
    let host := BytecodeRows.front (BytecodeRows.width i) ::
      (BytecodeRows.lateRows (BytecodeRows.geo i) ++ BytecodeRows.hostRows (BytecodeRows.native i)
        (recordShape v c :: Reduce.Ports.Epoch1.crossingShapes (BytecodeRows.geo i)))
    let rest := RowBlocks.nativeRow :: RowBlocks.batchRow ::
      (PublicRows.roundNodes .reduction r.logT r.reduceDegree ++
        (OpeningRows.window view view.grows).map Prod.snd)
    Checked ((withInteger m src c front access y).run q.spec
      (CoveredCycles.remaining_follows front fit pointer route cov c access seed xs y)) d
      (LivePost src.checked y d) (fun _ _ => True)
      (atNode q.uniform (⟨.draw .pointerCertificate 0, .binary (v.logRecords + 3)⟩ ::
        ((rows r.readEvents).map Prod.snd ++ ((rows r.valueEvents).map Prod.snd ++
          (host.map Prod.snd ++ rest))))) := by
  intro m src q r view host rest
  let _ : Choreo.HasUniformChallenges q.spec := ⟨q.uniform⟩
  refine ReservedExtraction.MemberWindow.priced i a front fit frame admitted m src y c access d _
    (wire := q.spec) _ ?_
  intro rs vs rd val readPrice valuePrice
  refine MemberRead.checked_suffix m src y c front access d rs vs rd val readPrice valuePrice
    _ valid ?_ (wire := q.spec) _
  intro view source x prep cl addr ranks point before added _ canonical _ advice evidence prepared
  obtain ⟨routed, _⟩ := MemberRam.routed front fit pointer route cov xs d live
  have read := MemberRead.recover source y d evidence (fun st lv =>
    MemberLoad.disjoint src.checked out d (keys st lv)
      (fun j k hk => digits j k (List.mem_append_left _ hk)) y st)
  exact MemberLive.live front fit pointer route cov xs c d agree hot parity y cl
    (fun _ => integerColumn m y.after prep) addr.address routed ranks point before added
    canonical advice prepared read

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedNative.SlotKeyBranches
