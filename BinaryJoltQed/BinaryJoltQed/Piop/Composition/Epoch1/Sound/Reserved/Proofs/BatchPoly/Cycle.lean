import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.BatchPoly.Memory
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.CycleJoin

/-!
# A slot polynomial through the reserved cycle continuation

The callback of the slot exchange starts with the checked cycle batch. That batch restricts a
slot polynomial from the slot point to the cycle point. The memory suffix after it tests the
router facts at these points. The facts make the restricted polynomial vanish. The prices are
those of `slot_callback_checked`.

## Main results

* `slot_callback_restricts`: the callback tests the restriction of the polynomial at the slot
  point of its input.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.BatchPoly

open Interactive Interaction PFunctor Hosted Verifier Verifier.Transcript Router.Cycles
open MvPolynomial
open Integer.Bridge CrossingRegistration CrossingRegistration.IntegerHost
open Ledger Ledger.Epoch1
open Commitment (reader)
open Router.Slots (Checked restrictSlots)
open Reduce.Ports.Epoch1 (Geometry crossingShapes)
open PathBudget (atNode)
open Verifier.Stages.Reduce.Cycles (degree)
open Memory.Bytecode (configuredHaltCheck entryResidualAt)
open private CrossingRegistration.cycle_data from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.CheckedOuter

local notation "replay" => CrossingRegistration.AdmittedShape.replay
local notation "rows" => PublicRows.rows

variable {s : Spec.Epoch1.Shape} (i : Spec.Epoch1.Instance s) (a : AdmittedShape.Auxiliary)
    {B : OracleBundle} {v : BridgeView B} {p : Placement (committedTable v)}
    (front : IntegerLayout p) (fit : BridgeShape p)
    (frame : p.frame = i.frame) (admitted : v.admitted = (reader i).admitted)

include frame admitted fit in
/-- **The memory suffix tests the router facts on the reader's rows.** This is
`memory_suffix_router_facts` with the rows of the reader's replay. -/
theorem router_suffix_at_reader (m : MJoin v) (source : IntegerSource m p)
    (y : CycleResult m.toJoinHost source.checked.links p) (c : PointerCertificateView v)
    (access : FrontAccess front) (d : B.Data)
    {wire : OracleProtocolSpec} [u : Choreo.HasUniformChallenges wire]
    (h : (withInteger m source c front access y).Follows wire) :
    let r := replay i a
    let view := ReductionRows.view i
    let host := BytecodeRows.front (BytecodeRows.width i) ::
      (BytecodeRows.lateRows (BytecodeRows.geo i) ++ BytecodeRows.hostRows (BytecodeRows.native i)
        (recordShape v c :: crossingShapes (BytecodeRows.geo i)))
    let rest := RowBlocks.nativeRow :: RowBlocks.batchRow ::
      (PublicRows.roundNodes .reduction r.logT r.reduceDegree ++
        (OpeningRows.window view view.grows).map Prod.snd)
    Checked ((withInteger m source c front access y).run wire h) d
      (RouterFacts m source y d []) (fun _ _ => True)
      (atNode u.uniform (⟨.draw .pointerCertificate 0, .binary (v.logRecords + 3)⟩ ::
        ((rows r.readEvents).map Prod.snd ++ ((rows r.valueEvents).map Prod.snd ++
          (host.map Prod.snd ++ rest))))) :=
  suffix_rows_at_reader i a front fit frame admitted m source y c access d h _
    fun rs vs rd rp val => memory_suffix_router_facts m source y c front access d rs vs rd rp val h

/-- **The cycle batch carries a slot polynomial to the router facts.** The batch restricts the
polynomial from the slot point to the cycle point. Let the router facts make the
restriction vanish. Then the continuation tests the restriction at the slot point.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` -/
theorem router_join_step (m : MJoin v) (source : IntegerSource m p)
    (c : PointerCertificateView v) (access : FrontAccess front)
    (stmt : m.toJoinHost.Statement) (d : B.Data) (r : ReplayShape)
    (dims : CycleDimensions m.toJoinHost r)
    (poly : MvPolynomial (Fin 17 ⊕ Fin v.admitted.logT) F128) (deg : ∀ j, poly.degreeOf j ≤ 2)
    (vanish : ∀ y : CycleResult m.toJoinHost source.checked.links p,
      RouterFacts m source y d [] → eval (Sum.elim (source.checked.slotPoint y)
        (m.toJoinHost.cyclePoint y.after.output)) poly = 0)
    {wire q : OracleProtocolSpec} [u : Choreo.HasUniformChallenges wire]
    [uq : Choreo.HasUniformChallenges q]
    (run : (IntegerSource.script m source c front access stmt).Follows wire)
    (runs : ∀ y, (withInteger m source c front access y).Follows q)
    (ns : List Ledger.Epoch1.Node)
    (last : ∀ y, Checked ((withInteger m source c front access y).run q (runs y)) d
      (RouterFacts m source y d []) (fun _ _ => True) (atNode uq.uniform ns)) :
    Checked ((IntegerSource.script m source c front access stmt).run wire run) d
      (restrictSlots poly (m.toJoinHost.native.view stmt).slotPoint = 0) (fun _ _ => True)
      (atNode u.uniform ((checkedCycleEvents r).flatMap Event.nodes ++ ns)) := by
  have first := NativeObligations.cycle_batch_restricts source.checked stmt d
    (phaseLoss r.linkGroups) poly deg
  rw [source.checked.cycle_weight_error_eq dims] at first
  rw [← cycleRows_nodes]
  refine checked_split_at_batch (b := q) (source.checked.run stmt) source.checked.checkedPhases
    (withInteger m source c front access) runs run d _ ns
    (fun w => PathBudget.atNode_prepend_binary uq.uniform w (source.checked.run_prices dims) ns)
    first ?_
  intro tr _ _
  rw [CrossingRegistration.cycle_data source.checked stmt d tr]
  exact (last _).weaken (vanish _) (fun _ _ h => h)

include frame admitted in
/-- **The slot callback tests a slot polynomial.** Let the router facts on the committed trace
make the polynomial vanish. Then the callback tests the restriction of the polynomial at the
slot point of its input. The price is that of `slot_callback_checked`. -/
theorem slot_callback_restricts (pointer : ℕ → ℕ) (route : Straddle.Family → ℕ → ℕ)
    (cov : Coverage v) (c : PointerCertificateView v) (access : FrontAccess front)
    (seed d : B.Data) (xs : Selections p.frame)
    (out : CoveredCycles.Result front pointer route cov xs)
    (occupied : (replay i a).reserved = some (AdmittedShape.bridgeOf
      (registeredWindows v (Integer.Bridge.readPlan v) front.front.endpoints)))
    (poly : MvPolynomial (Fin 17 ⊕ Fin v.admitted.logT) F128) (deg : ∀ j, poly.degreeOf j ≤ 2)
    (vanish : ∀ x t, Configured.RouterMirrors (v.trace d) x t →
      configuredHaltCheck v.admitted v.bytecode = true →
      entryResidualAt v.admitted (v.trace d) (x ∘ Router.Slots.bitSlot) = 0 →
      eval (Sum.elim x t) poly = 0) :
    let r := replay i a
    let pre := (r.frontEvents ++ r.outerEvents).flatMap Event.nodes ++
      (rows r.slotEvents).map Prod.snd
    letI : Choreo.HasUniformChallenges (CoveredCycles.localTail front).spec :=
      ⟨(CoveredCycles.localTail front).uniform⟩
    Checked (CoveredCycles.run front fit pointer route cov c access seed xs out) d
      (restrictSlots poly (inputOf v.admitted p.frame
        (CoveredCycles.gathers front pointer route cov xs) out).slotPoint = 0) (fun _ _ => True)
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
      (Placed.fixed p v.bytecode route) xs (IntegerHost.parts front pointer route cov xs)
      rfl
  have cut := JoinRows.reserved_rows_after_slots i a v c front.front.endpoints occupied
  dsimp only at cut
  rw [List.append_assoc _ ((checkedCycleEvents r).flatMap Event.nodes)] at cut
  rw [cut, List.drop_left]
  have facts : ∀ y : CycleResult m.toJoinHost src.checked.links p,
      RouterFacts m src y d [] → eval (Sum.elim (src.checked.slotPoint y)
        (m.toJoinHost.cyclePoint y.after.output)) poly = 0 := by
    rintro y ⟨mirrors, halt, entry⟩
    rw [src.same_trace d] at mirrors entry
    exact vanish _ _ mirrors halt entry
  refine router_join_step front m src c access out d r dims poly deg facts
    (wire := (CoveredCycles.localTail front).spec) (q := q.spec)
    (CoveredCycles.follows front fit pointer route cov c access seed xs out)
    (CoveredCycles.remaining_follows front fit pointer route cov c access seed xs) _ ?_
  exact fun y => router_suffix_at_reader i a front fit frame admitted m src y c access d
    (wire := q.spec)
    (CoveredCycles.remaining_follows front fit pointer route cov c access seed xs y)

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.BatchPoly
