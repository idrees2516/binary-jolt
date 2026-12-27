import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.CycleJoin
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.SlotCarry
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.ReboundCoverage

/-!
# Reserved coverage and slot prices

An empty membership point has a unique outcome and consumes no ledger row.
The next draw always contains two membership coefficients in addition to the
native endpoints. The slot wire starts at the following row for every report.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction

open scoped ENNReal
open Interactive Interaction OracleComp PFunctor FreeM Verifier Verifier.Transcript
open Classical Ledger Ledger.Epoch1 Integer.Bridge
open CrossingRegistration CrossingRegistration.IntegerHost
open Router.Slots (Checked)
open Memory.Bytecode.HostComposition (errors)
open Commitment (reader)
open PathBudget (atNode coverageNodes coverageUniform)

local notation "replay" => CrossingRegistration.AdmittedShape.replay
local notation "rows" => PublicRows.rows

/-- The two coverage draws leave the suffix at its own local position zero,
including when only the coefficient vector contributes a row. -/
theorem coverage_price_split (m e : ℕ) {q : OracleProtocolSpec}
    (u : Choreo.UniformChallenges q)
    (w : Choreo.UniformChallenges (FreeM.append (coverageProtocolSpec m e) fun _ => q))
    (ns : List Ledger.Epoch1.Node) :
    atNode w (coverageNodes m ++ ns) =
      errors (atNode (coverageUniform m e) (coverageNodes m)) (atNode u ns) := by
  let t := @Choreo.UniformChallenges.challenge (Fin m → F128) inferInstance _
    (@Choreo.UniformChallenges.challenge (Fin (e + 2) → F128) inferInstance _ u)
  rw [(PathBudget.uniform_independent w t _).2]
  have coeff := (BinarySample.vector (show 0 < e + 2 by omega)).charged
  have empty : Subsingleton (Fin 0 → F128) :=
    ⟨fun _ _ => funext fun j => Fin.elim0 j⟩
  funext c
  rcases c with ⟨⟨⟩ | ⟨⟨⟩, ⟨⟩ | ⟨⟨⟩, child⟩⟩, hc⟩
  · cases m <;> rfl
  · change (if Subsingleton (Fin (e + 2) → F128) then 0 else
      PathBudget.lookup (coverageNodes m ++ ns) ((if Subsingleton (Fin m → F128) then 0 else 1) + 0)) =
      (if Subsingleton (Fin (e + 2) → F128) then 0 else
      PathBudget.lookup (coverageNodes m) ((if Subsingleton (Fin m → F128) then 0 else 1) + 0))
    cases m with
    | zero => rw [ite_eq_left empty]; rfl
    | succ n => rw [ite_eq_right (BinarySample.vector (Nat.succ_pos n)).charged]; rfl
  · have step (k : ℕ) :
        PathBudget.lookup (coverageNodes m ++ ns)
          ((if Subsingleton (Fin m → F128) then 0 else 1) +
            ((if Subsingleton (Fin (e + 2) → F128) then 0 else 1) + k)) =
          PathBudget.lookup ns k := by
      rw [ite_eq_right coeff]
      cases m with
      | zero =>
        rw [ite_eq_left empty, Nat.zero_add, Nat.add_comm 1 k]
        rfl
      | succ n =>
        rw [ite_eq_right (BinarySample.vector (Nat.succ_pos n)).charged,
          Nat.add_comm 1 k, Nat.add_comm 1 (k + 1)]
        rfl
    let node : ChallengeNode oracleRoles q := ⟨child, hc⟩
    change (if Subsingleton ((challengeSpec oracleRoles q).Range node) then 0 else
      PathBudget.lookup (coverageNodes m ++ ns)
        ((if Subsingleton (Fin m → F128) then 0 else 1) +
          ((if Subsingleton (Fin (e + 2) → F128) then 0 else 1) + phasePosition u node))) =
      atNode u ns node
    rw [step]
    rfl

variable {s : Spec.Epoch1.Shape} (i : Spec.Epoch1.Instance s) (a : AdmittedShape.Auxiliary)

include a in
/-- A change of placed header transports both the wire and its prices. -/
theorem slot_wire_price {f : Spec.Epoch1.PlacedHeader} (frame : f = i.frame)
    {q : OracleProtocolSpec} (u : Choreo.UniformChallenges q)
    (w : Choreo.UniformChallenges (GroupedSlots.wire f q)) (ns : List Ledger.Epoch1.Node) :
    atNode w ((PublicRows.slotRows s).map Prod.snd ++ ns) =
      BudgetSlots.wirePrice f (atNode u ns) := by
  subst f
  exact (BudgetSlots.wire i a u w ns).2

variable {B : OracleBundle} {v : BridgeView B} {p : Placement (committedTable v)}
    (front : IntegerLayout p) (fit : BridgeShape p)
    (frame : p.frame = i.frame) (admitted : v.admitted = (reader i).admitted)
    (pointer : ℕ → ℕ) (route : Straddle.Family → ℕ → ℕ)
    (c : PointerCertificateView v) (access : FrontAccess front) (seed d : B.Data)
    (occupied : (replay i a).reserved = some (AdmittedShape.bridgeOf
      (registeredWindows v (Integer.Bridge.readPlan v) front.front.endpoints)))

include occupied c in
/-- Remove the front and outer windows, then expose coverage and the four
possible slot schedules ahead of the common cycle suffix. -/
theorem coverage_nodes_cut :
    let r := replay i a
    let before := (r.frontEvents ++ r.outerEvents).flatMap Event.nodes
    let pre := before ++ (rows r.slotEvents).map Prod.snd
    (reservedNodes s).drop before.length = coverageNodes v.logRecords ++
      ((PublicRows.slotRows s).map Prod.snd ++ (reservedNodes s).drop pre.length) := by
  intro r before pre
  have split : (rows r.slotEvents).map Prod.snd = coverageNodes v.logRecords ++
      (PublicRows.slotRows s).map Prod.snd := by
    rw [PublicRows.slots i a, PublicRows.coverage, occupied, List.map_append]
    simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    change (PublicRows.coverageAt v.logRecords v.registration.endpointCount).map Prod.snd ++ _ = _
    unfold PublicRows.coverageAt coverageNodes
    by_cases h : v.logRecords = 0 <;> simp only [h, ↓reduceIte] <;> rfl
  have cut := JoinRows.reserved_rows_after_slots i a v c front.front.endpoints occupied
  dsimp only at cut
  rw [List.append_assoc _ ((checkedCycleEvents r).flatMap Event.nodes)] at cut
  rw [cut, List.drop_left, List.append_assoc before, List.drop_left, split, List.append_assoc]

include frame admitted occupied in
/-- For every coverage output, the slot exchange carries the same two assertions
to the cycle test on the original committed sheets. -/
private theorem after_coverage_checked (cov : Coverage v) :
    let r := replay i a
    let pre := (r.frontEvents ++ r.outerEvents).flatMap Event.nodes ++
      (rows r.slotEvents).map Prod.snd
    letI : Choreo.HasUniformChallenges (CoveredCycles.moves front).spec :=
      ⟨(CoveredCycles.moves front).uniform⟩
    Checked (CoveredCycles.afterCoverage front fit pointer route cov c access seed) d
      ((v.pointer.OneHot v.live d ∧ ParityCoverage v d) ∧ AdviceOpening front access d)
      (fun _ _ => True)
      (atNode (CoveredCycles.moves front).uniform ((PublicRows.slotRows s).map Prod.snd ++
        (reservedNodes s).drop pre.length)) := by
  intro r pre
  let tail := CoveredCycles.localTail front
  let _ : Choreo.HasUniformChallenges tail.spec := ⟨tail.uniform⟩
  let ns := (reservedNodes s).drop pre.length
  erw [slot_wire_price i a frame tail.uniform (CoveredCycles.moves front).uniform ns]
  exact SlotCarry.fixed_through_exchange v.bytecode d _ (atNode tail.uniform ns) (Batches.discard B ())
    (CoveredCycles.closing front pointer route cov)
    (AdmittedShape.coverage_active front pointer cov)
    (CoveredCycles.run front fit pointer route cov c access seed)
    (fun xs out => slot_callback_checked i a front fit frame admitted pointer route cov c access
      seed d xs out occupied)

include frame admitted occupied in
/-- On the report's actual wire the coverage protocol preserves the datum. The fixed pointer and
parity assertions therefore pass through both draws. -/
theorem coverage_preserves_fixed_tests [u : Choreo.HasUniformChallenges (ReboundCoverage.actualSpec front)] :
    let r := replay i a
    let before := (r.frontEvents ++ r.outerEvents).flatMap Event.nodes
    Checked (ReboundCoverage.bindCoverage front fit pointer route c access seed) d
      ((v.pointer.OneHot v.live d ∧ ParityCoverage v d) ∧ AdviceOpening front access d)
      (fun _ _ => True)
      (atNode u.uniform ((reservedNodes s).drop before.length)) := by
  intro r before
  let tail := CoveredCycles.moves front
  let ub : Choreo.HasUniformChallenges tail.spec := ⟨tail.uniform⟩
  let ua : Choreo.HasUniformChallenges (coverageProtocolSpec v.logRecords v.registration.endpointCount) :=
    ⟨coverageUniform v.logRecords v.registration.endpointCount⟩
  rw [coverage_nodes_cut i a front c occupied,
    coverage_price_split v.logRecords v.registration.endpointCount tail.uniform u.uniform]
  refine CrossingRegistration.rbrTree_change_sampler (u := @Choreo.HasUniformChallenges.append
    (coverageProtocolSpec v.logRecords v.registration.endpointCount) (fun _ => tail.spec)
    ua (fun _ => ub)) (v := u) ?_
  refine SlotCarry.fixed_through_bind d _ _ (coverageProtocol v v.registration.endpointValues)
    (fun cov => CoveredCycles.afterCoverage front fit pointer route cov c access seed) _ ?_ ?_
  · intro tr
    rw [ReboundCoverage.draws]
  · exact fun cov => after_coverage_checked i a front fit frame admitted pointer route
      c access seed d occupied cov

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction
