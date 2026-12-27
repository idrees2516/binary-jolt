import BinaryJoltQed.Piop.Composition.Full.Interface.Host.Slot.Handoff

/-!
# The slot batch's split soundness from the lane test and the rounds

The slot batch with gathers draws the lane pair, then the mix, then runs its 17 rounds
(`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream`, the lane pair;
`crates/binary-jolt-verifier/src/stages/engine.rs::verify` and
`crates/binary-jolt-verifier/src/stages/engine/prefix.rs::reduce`, the mix;
`crates/binary-jolt-verifier/src/sumcheck/stream.rs::Channel::reduce_prefix_in`, the rounds). The
closing gather needs the batch's soundness in a split form (`SlotHandoff.BatchSound`): a state after
the lane pair that keeps the gathered part of the start, and a lane bound from a false native part
alone.

This file derives that form from two facts about the batch (`SlotHandoff.BatchSound.ofTail`):
the lane test, which combines the native slot input claims with the lane pair, passes a false
native part at one loss; and the batch after the lane pair is certified from the gathered part
and the lane test. One certificate of the whole batch from the conjunction of the two parts would
not do: when only the gathered part is false, it may charge the lane pair, and then it certifies
nothing after a lane pair that passes. The gathered part is the sum that the rounds check, so the
lane pair must not be charged for it.

## Main definitions

* `Schedule.SlotHandoff.afterLanesScript`: the slot batch after its lane pair.
* `Schedule.SlotHandoff.BatchSound.ofTail`: the batch's split soundness from the lane test and
  the certificate after the lane pair.
* `Schedule.SlotHandoff.BatchSound.ofLaneTest`: the same with Rust's lane test, from the
  certificate after the lane pair alone.

## Main results

* `checked_challenge_inv`: a certificate of a draw gives the state after the draw, its bound and
  the certificates of the branches.
* `Schedule.SlotHandoff.prEvent_laneTest_le`: from false native slot claims, a uniform lane pair
  passes the lane test with chance at most one loss.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor OracleComp
open Router.Slots (Checked Errors)
open Verifier.Transcript (F128)
open VirtualOperands (ExitShape)
open Router.Slots.Virtual (Weights)
open scoped ENNReal

/-- **A certificate of a draw splits at the draw.** It names a state after the draw that a false
start reaches with chance at most the root's error, and certifies each branch from that state.
This is the converse of `Router.Slots.Checked.draw`. -/
theorem checked_challenge_inv {O M : OracleBundle} {A : Type} {p : OracleProtocolSpec}
    [Choreo.HasUniformChallenges p] {C : Type} [SampleableType C]
    {k : C → Choreo .oracle (.base O) M Unit Unit A p} {data : O.Data} {state : Prop}
    {post : A → M.Data → Prop} {err : Errors (OracleProtocolSpec.challenge C p)}
    (cert : Checked (.challenge C k) data state post err) :
    ∃ next : C → Prop, (¬ state → Pr{let c ← $ᵗ C}[next c] ≤ err ⟨.inl ⟨⟩, rfl⟩) ∧
      ∀ c, Checked (k c) data (next c) post (errChild oracleRoles err c) := by
  obtain ⟨tree⟩ := cert
  cases tree with
  | proverMove hsender => cases hsender
  | challenge hrec next hbound branches => exact ⟨next, hbound, fun c => ⟨branches c⟩⟩

namespace Schedule

variable {I : Type} {B : OracleBundle} {σ : Type}

namespace SlotHandoff

variable {d : CycleJoinStage I B σ} (h : SlotHandoff d)

/-- **The slot batch after its lane pair**, at the outer output `y`, the gather draw
$(\sigma, \lambda)$ and the lane pair: it draws the mix, then runs the carried rounds.
`crates/binary-jolt-verifier/src/stages/engine.rs::verify`,
`crates/binary-jolt-verifier/src/stages/engine/prefix.rs::reduce`,
`crates/binary-jolt-verifier/src/sumcheck/stream.rs::Channel::reduce_prefix_in` -/
def afterLanesScript (y : d.host.Outer) (sigma : Fin d.view.logRecords → F128)
    (lambdas : Fin 5 → F128) (lanes : Fin 2 → F128) :
    Choreo .oracle (.base B) B Unit Unit d.link.Pre
      (OracleProtocolSpec.challenge Weights (slotRoundsSpec h.exit)) :=
  .challenge Weights fun mix => h.rounds y sigma lambdas lanes mix

variable {h} {data : B.Data}
  {gathered native : d.host.Outer → (Fin d.view.logRecords → F128) → (Fin 5 → F128) → Prop}
  {post : d.link.Pre → B.Data → Prop} {roundsErr : Errors (slotRoundsSpec h.exit)}
  {tailErr : Errors (OracleProtocolSpec.challenge Weights (slotRoundsSpec h.exit))}

/-- **The slot batch's split soundness from the lane test and the batch after the lane pair.**

* `laneOk y sigma lambdas lanes` is the lane test: the native slot input claims combined with
  the lane pair. From a false native part, a uniform lane pair passes it with chance at most one
  loss (`lanesBound`): the combination is affine in $(c_A, c_B)$.
* `tail`: the batch after the lane pair is certified from the gathered part and the lane test,
  at an error that charges the mix one loss (`mixErr`) and the rounds at most `roundsErr`
  (`roundsLe`).

The state after the lane pair is the gathered part and the lane test, so it keeps the gathered
part. The state after the mix is the one the tail's certificate names.
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream` (the lane pair),
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::Slots::inputs`,
`crates/binary-jolt-verifier/src/stages/engine.rs::verify`,
`crates/binary-jolt-verifier/src/stages/engine/prefix.rs::reduce`,
`crates/binary-jolt-verifier/src/sumcheck/stream.rs::Channel::reduce_prefix_in` -/
def BatchSound.ofTail
    (laneOk : d.host.Outer → (Fin d.view.logRecords → F128) → (Fin 5 → F128) →
      (Fin 2 → F128) → Prop)
    (lanesBound : ∀ y sigma lambdas, ¬ native y sigma lambdas →
      Pr{let c ← $ᵗ (Fin 2 → F128)}[laneOk y sigma lambdas c] ≤ Ledger.nodeError 1)
    (tail : ∀ y sigma lambdas lanes, Checked (h.afterLanesScript y sigma lambdas lanes) data
      (gathered y sigma lambdas ∧ laneOk y sigma lambdas lanes) post tailErr)
    (mixErr : tailErr ⟨.inl ⟨⟩, rfl⟩ ≤ Ledger.nodeError 1)
    (roundsLe : ∀ mix c, errChild oracleRoles tailErr mix c ≤ roundsErr c) :
    h.BatchSound data gathered native post roundsErr where
  afterLanes y sigma lambdas lanes := gathered y sigma lambdas ∧ laneOk y sigma lambdas lanes
  afterMix y sigma lambdas lanes := Classical.choose (checked_challenge_inv (tail y sigma lambdas
    lanes))
  lanes_gathered _ _ _ _ held := held.1
  lanes_bound y sigma lambdas false_native :=
    (prEvent_mono _ _ _ fun _ held => held.2).trans (lanesBound y sigma lambdas false_native)
  mix_bound y sigma lambdas lanes false_lanes :=
    ((Classical.choose_spec (checked_challenge_inv (tail y sigma lambdas lanes))).1
      false_lanes).trans mixErr
  rounds_checked y sigma lambdas lanes mix := checked_of_errors_le
    ((Classical.choose_spec (checked_challenge_inv (tail y sigma lambdas lanes))).2 mix)
    (roundsLe mix)

/-- **A false native part passes the lane test rarely.** If the three native slot claims are not
the true lane factor values at the outer point, the lane test is a nonzero affine form in the lane
pair, $c_A (v_A - t_A) + c_B (v_B - t_B) + (v_C - t_C) = 0$: the control term is the same on both
sides. A uniform lane pair passes it with chance at most one loss.
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream` (the lane pair),
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::Slots::inputs` -/
theorem prEvent_laneTest_le (h : SlotHandoff d) (data : B.Data) (y : d.host.Outer)
    (false_native : ¬ h.NativeClaimsHold data y) :
    Pr{let c ← $ᵗ (Fin 2 → F128)}[h.LaneTest data y c] ≤ Ledger.nodeError 1 := by
  let v := h.routing.factorTriple (h.inputOf y).outerPoint data
  let diff : Fin 3 → F128 :=
    ![(h.inputOf y).valueC - v.2.2, (h.inputOf y).valueA - v.1, (h.inputOf y).valueB - v.2.1]
  have nonzero : diff ≠ 0 := by
    intro zero
    apply false_native
    exact Prod.ext (sub_eq_zero.mp (congrFun zero 1))
      (Prod.ext (sub_eq_zero.mp (congrFun zero 2)) (sub_eq_zero.mp (congrFun zero 0)))
  have event (c : Fin 2 → F128) :
      h.LaneTest data y c ↔
        dotProduct (CoreDefinitions.AffineSpaceGenerator F128 2 c) diff = 0 := by
    rw [dotProduct, Fin.sum_univ_three]
    change c 0 * (h.inputOf y).valueA + c 1 * (h.inputOf y).valueB + (h.inputOf y).valueC + _ =
      c 0 * v.1 + c 1 * v.2.1 + v.2.2 + _ ↔
      1 * ((h.inputOf y).valueC - v.2.2) + c 0 * ((h.inputOf y).valueA - v.1) +
        c 1 * ((h.inputOf y).valueB - v.2.1) = 0
    dsimp only [trueInputOf]
    rw [add_left_inj, ← sub_eq_zero]
    apply iff_of_eq
    congr 1
    ring
  refine (prEvent_mono _ _ _ fun c held => (event c).1 held).trans
    ((CoreDefinitions.prob_dotProduct_affineSpaceGenerator_eq_zero_le 2 diff nonzero).trans_eq ?_)
  change _ = ((1 : ℕ) : ℝ≥0∞) / (Fintype.card F128 : ℝ≥0∞)
  rw [Nat.cast_one]

/-- **The slot batch's split soundness from the batch after the lane pair alone.** The native
part is that the native slot claims hold (`NativeClaimsHold`), and the lane test is Rust's
combination of those claims with the lane pair (`LaneTest`), whose one-loss bound is
`prEvent_laneTest_le`. What is left is the certificate `tail` of the batch after the lane pair
(`afterLanesScript`): the mix and the carried rounds, from the gathered part and the lane test,
at an error that charges the mix one loss (`mixErr`) and the rounds at most `roundsErr`
(`roundsLe`).
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream` (the lane pair),
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::Slots::inputs`,
`crates/binary-jolt-verifier/src/stages/engine.rs::verify`,
`crates/binary-jolt-verifier/src/stages/engine/prefix.rs::reduce`,
`crates/binary-jolt-verifier/src/sumcheck/stream.rs::Channel::reduce_prefix_in` -/
def BatchSound.ofLaneTest
    (tail : ∀ y sigma lambdas lanes, Checked (h.afterLanesScript y sigma lambdas lanes) data
      (gathered y sigma lambdas ∧ h.LaneTest data y lanes) post tailErr)
    (mixErr : tailErr ⟨.inl ⟨⟩, rfl⟩ ≤ Ledger.nodeError 1)
    (roundsLe : ∀ mix c, errChild oracleRoles tailErr mix c ≤ roundsErr c) :
    h.BatchSound data gathered (fun y _ _ => h.NativeClaimsHold data y) post roundsErr :=
  BatchSound.ofTail (fun y _ _ lanes => h.LaneTest data y lanes)
    (fun y _ _ false_native => prEvent_laneTest_le h data y false_native) tail mixErr roundsLe

end SlotHandoff

end Schedule

end BinaryJoltQed.Piop.Composition.Full
