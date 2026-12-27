import BinaryJoltQed.Piop.Composition.Full.Interface.Host.Peel.Affine

/-!
# The coefficient draw of a gather that does not close the slot inputs

A gather that does not close the slot inputs draws one vector under its grinding phase: the head
groups (a binary product's record point) followed by its gather coefficients
(`Ledger.Epoch1.gatherParts` with `closing = false`). The lane pair and the mix are left to the
slot batch. This file gives that draw as a script and as a schedule step that stores the vector
(`peelGather`, `Schedule.peelStep`), prices it at the phase's row (`peelRows_price`), and
certifies the step from any start whose falsity the draw catches at the row's error
(`Schedule.peelStep_checkedAt`).

## Main definitions

* `peelGatherSpec`, `peelGather`: the one draw of a gather that does not close.
* `Schedule.peelStep`: that draw as a schedule step that stores the vector.

## Main results

* `exactlyPricedBy_peelGather`, `peelRows_price`: the phase's row prices the draw exactly, at the
  loss of its one part.
* `Schedule.peelStep_checkedAt`: the step is certified at the row from a start to "the residual
  through the gather is zero", given the draw's bound.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor OracleComp
open Router.Slots (Checked)
open Verifier.Transcript (F128)
open Ledger (ChallengeGroup GroupKind group)
open Ledger.Epoch1 (coordinates)
open Ledger.Full (lift)
open scoped ENNReal

/-- **The wire of a gather that does not close the slot inputs**: one vector of `n` coordinates.
`crates/binary-jolt-verifier/src/grinding/phase.rs::PhaseGroups::binary_gather`,
`crates/binary-jolt-verifier/src/grinding/phase.rs::PhaseGroups::straddle_gather` -/
abbrev peelGatherSpec (n : ℕ) : OracleProtocolSpec :=
  OracleProtocolSpec.challenge (Fin n → F128) OracleProtocolSpec.done

/-- **The draw of a gather that does not close, as a script**: it draws the vector and returns
it. It keeps the committed data. -/
def peelGather (B : OracleBundle) (n : ℕ) :
    Choreo .oracle (.base B) B Unit Unit (Fin n → F128) (peelGatherSpec n) :=
  .challenge _ fun c => Choreo.done c (OracleMap.id (Choreo.OracleScope.base B).bundle)

/-- **A gather phase that does not close is one draw** of the head's coordinates and the
coefficients. -/
theorem challengesThen_peelGatherParts (head : List ChallengeGroup) (claims : ℕ) :
    challengesThen ((Ledger.Epoch1.gatherParts head claims false).map coordinates)
        OracleProtocolSpec.done =
      peelGatherSpec (coordinates head + claims) := by
  simp only [Ledger.Epoch1.gatherParts, Bool.false_eq_true, ↓reduceIte, List.map_cons,
    List.map_nil, coordinates_append, coordinates_group, GroupKind.len, challengesThen]

/-- **The row of a gather phase that does not close prices its draw exactly.**
`crates/binary-jolt-verifier/src/grinding/phase.rs::PhaseGroups::binary_gather` -/
theorem exactlyPricedBy_peelGather (site : Ledger.Epoch1.Site) {guard : Ledger.Epoch1.Guard}
    (priced : guard.priced = true) (head : List ChallengeGroup) {claims n : ℕ}
    (pos : claims ≠ 0) (width : coordinates head + claims = n) :
    ExactlyPricedBy (lift (Ledger.Epoch1.draw site guard
        (Ledger.Epoch1.gatherParts head claims false))) (peelGatherSpec n) := by
  subst width
  rw [← challengesThen_peelGatherParts]
  refine exactlyPricedBy_liftPhase site priced _ fun part mem => ?_
  simp only [Ledger.Epoch1.gatherParts, Bool.false_eq_true, ↓reduceIte, List.mem_cons,
    List.mem_nil_iff, or_false] at mem
  subst mem
  rw [coordinates_append, coordinates_group]
  simp only [GroupKind.len]
  omega

/-- **The ledger charges the draw of a gather that does not close the loss of its one part**:
the head's loss plus one, as the head and the coefficients enter one relation.
`crates/binary-jolt-verifier/src/grinding/phase.rs::PhaseGroups::binary_gather` -/
theorem peelRows_price (site : Ledger.Epoch1.Site) {guard : Ledger.Epoch1.Guard}
    (priced : guard.priced = true) (head : List ChallengeGroup) {claims n : ℕ}
    (pos : claims ≠ 0) (width : coordinates head + claims = n) :
    ledgerError (lift (Ledger.Epoch1.draw site guard
        (Ledger.Epoch1.gatherParts head claims false))) (peelGatherSpec n) ⟨.inl ⟨⟩, rfl⟩ =
      Ledger.nodeError (Ledger.phaseLoss (head ++ group (.linear claims) 0)) := by
  subst width
  have nz : coordinates (head ++ group (.linear claims) 0) ≠ 0 := by
    rw [coordinates_append, coordinates_group]
    simp only [GroupKind.len]
    omega
  have nodes : (ledgerNodes (lift (Ledger.Epoch1.draw site guard
      (Ledger.Epoch1.gatherParts head claims false)))).map (·.charge.error) =
      [Ledger.nodeError (Ledger.phaseLoss (head ++ group (.linear claims) 0))] := by
    unfold Ledger.Epoch1.draw Ledger.Epoch1.fieldDraw
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by
      simpa only [Ledger.Epoch1.gatherParts, Bool.false_eq_true, ↓reduceIte, List.flatten_cons,
        List.flatten_nil, List.append_nil] using nz))]
    simp [ledgerNodes, lift, Ledger.Full.Event.nodes, Ledger.Epoch1.Event.nodes,
      Ledger.Epoch1.Squeeze.nodes, priced, Ledger.Epoch1.gatherParts, nz, Ledger.Full.Node.ofBase,
      Ledger.Full.Charge.error, Ledger.Price.error, Ledger.Price.idealError,
      Ledger.Epoch1.Field.price]
  have wide : ¬ Subsingleton (Fin (coordinates head + claims) → F128) := fun single => by
    have := (subsingleton_vector_iff F128 _).mp single
    omega
  unfold ledgerError
  split
  · exact (wide ‹_›).elim
  · rw [← List.getElem?_map, nodes]
    rfl

namespace Schedule

variable {I : Type} {B : OracleBundle} {σ : Type}

/-- **The draw of a gather that does not close, as a schedule step.** It draws the vector and
stores it in the value passed on with `store`. -/
def peelStep (n : ℕ) (store : σ → (Fin n → F128) → σ) : Step I B σ :=
  Step.ofScript (peelGatherSpec n) (fun _ _ => peelGather B n) store

/-- The draw's script keeps the committed data. -/
theorem peelGather_keeps {n : ℕ} (data : B.Data) (tr) :
    ((peelGather B n).eval data tr).2.2 = data := rfl

/-- **The draw of a gather that does not close is certified at its row** from a start `pre` to
"the residual through the gather is zero", `through w = 0`. The premise is the draw's own bound:
from a false start, uniform vectors make the stored residual vanish with chance at most the
row's error.
`crates/binary-jolt-verifier/src/grinding/phase.rs::PhaseSite` -/
theorem peelStep_checkedAt {n : ℕ} (store : σ → (Fin n → F128) → σ)
    (rows : List Ledger.Full.Event) (i : I) (data : B.Data) {pre : σ → Prop}
    (through : σ → F128) (exact : ExactlyPricedBy rows (peelGatherSpec n))
    (bound : ∀ v, ¬ pre v → Pr{let c ← $ᵗ (Fin n → F128)}[through (store v c) = 0] ≤
      ledgerError rows (peelGatherSpec n) ⟨.inl ⟨⟩, rfl⟩) :
    (peelStep n store : Step I B σ).CheckedAt rows i data pre fun w => through w = 0 := by
  refine Step.checkedAt_ofScript _ _ store rows i data (mid := fun v c _ => through (store v c) = 0)
    exact (fun _ tr => peelGather_keeps data tr) (fun v => ?_) fun _ _ held => held
  refine Checked.draw (fun c => through (store v c) = 0) (bound v) fun c => ?_
  by_cases holds : through (store v c) = 0
  · exact Checked.of_holds holds
  · exact Checked.impossible fun _ accepts => holds accepts

end Schedule

end BinaryJoltQed.Piop.Composition.Full
