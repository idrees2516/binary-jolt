import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Unreserved
import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.FrontRows
import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.SharedTickDraws

/-!
# Exact pricing of Spartan's outer Sum-check

The ledger rows of `spartan.outer` (`Ledger.Full.FullShape.outerEvents`) price the stage's
protocol exactly: every priced draw has a row, and every path uses all of them. The stage runs,
in Rust's order (`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::outer_stream`):

1. with a BitZ front, the sparse prologue: one nonce, then the sparse and auxiliary coefficients.
   The protocol draws them as one vector (`Integer.Records.sparseDrawProtocolSpec`), and the
   ledger prices them with the one nonce row; the draws themselves are covered;
2. the F2 phase: $\tau$ over $6 + t$ coordinates and each product's point, one vector;
3. the batch: the batching coefficients, the hosted rounds, and the prover's values
   (`Hosted.hostProtocolSpec` at the outer native shape).

The batch has one round per round of its longest window. So the rounds match row for row when the
members' windows have the lengths of the ledger's members (`hostRounds_eq_hostedLength`).

Without a front and without products, the stage is the epoch-1 outer batch that the full
configuration runs without an M reservation (`Schedule.Unreserved.outerStep`), and its rows price
that batch's protocol `Epoch1.IndexedOuter.spec` exactly (`outerEvents_exactlyPricedBy_indexed`).

## Main results

* `hostBatch_pricedByNodeCount`: a host batch takes one node for its coefficients and one
  per round.
* `outerBatch_exactlyPricedBy`: the F2 draw and the batch are exactly priced by their rows.
* `sparseEvents_exactlyPricedBy`: the sparse prologue is exactly priced by its rows.
* `outerEvents_exactlyPricedBy`: the whole stage, with or without a front.
* `outerEvents_exactlyPricedBy_indexed`: the stage without a front or products is the epoch-1
  outer batch, exactly priced.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor Hosted
open Verifier.Transcript (F128)
open Ledger (ChallengeGroup group)
open Ledger.Epoch1 (coordinates FrontShape)
open Ledger.Full (FullShape lift)

/-! ### Round counts -/

/-- **The ledger's hosted rounds are those of the longest window**: the native rounds, or a
member's degree list when it is longer. -/
theorem length_hostedDegrees (rounds degree : ℕ) (members : List (List ℕ)) :
    (Ledger.hostedDegrees rounds degree members).length =
      members.foldr (fun degrees longest => max degrees.length longest) rounds := by
  simp only [Ledger.hostedDegrees, List.length_ofFn]

/-- **A host batch has the ledger's rounds** when its members' windows have the lengths of the
ledger's member degree lists, in order. Both take the longest window.
`crates/binary-jolt-verifier/src/stages/hosted.rs::HostSchedule::rounds` -/
theorem hostRounds_eq_hostedLength (shape : NativeShape) (degree : ℕ) :
    ∀ (shapes : List MemberShape) (members : List (List ℕ)),
      members.map List.length = shapes.map MemberShape.windowLength →
      hostRounds shape shapes = (Ledger.hostedDegrees shape.rounds degree members).length
  | [], [], _ => by rw [length_hostedDegrees]; rfl
  | [], _ :: _, lengths => nomatch lengths
  | _ :: _, [], lengths => nomatch lengths
  | member :: shapes, degrees :: members, lengths => by
    simp only [List.map_cons, List.cons.injEq] at lengths
    have rest := hostRounds_eq_hostedLength shape degree shapes members lengths.2
    rw [length_hostedDegrees] at rest ⊢
    simp only [hostRounds, List.foldr_cons] at rest ⊢
    rw [← rest, lengths.1]

/-- **A hosted Sum-check window of the ledger has one node per round.** -/
theorem length_nodes_hostedSumcheck (stage : Ledger.Epoch1.Stage) (field : Ledger.Epoch1.Field)
    (rounds degree : ℕ) (members : List (List ℕ)) :
    ((Ledger.Epoch1.sumcheck ⟨stage, field, rounds, degree, members, [], []⟩).flatMap
        Ledger.Epoch1.Event.nodes).length =
      (Ledger.hostedDegrees rounds degree members).length := by
  unfold Ledger.Epoch1.sumcheck
  split_ifs with empty
  · rw [List.isEmpty_iff.1 empty]
    rfl
  · simp [Ledger.Epoch1.Event.nodes, Ledger.Epoch1.Window.nodes, Ledger.Epoch1.Window.degrees]

/-- **A batch's terminal check and output absorb have no node.** -/
theorem length_ledgerNodes_exit (stage : Ledger.Epoch1.Stage) (closure : Ledger.Epoch1.Closure) :
    (ledgerNodes (lift (Ledger.Epoch1.exit stage closure))).length = 0 :=
  rfl

/-! ### The batch -/

/-- **A host batch takes one node for its coefficients and one per round.** The verifier draws one
coefficient for each native claim and each member, then one field element per round. Rust draws
the coefficients one challenge at a time
(`crates/binary-jolt-verifier/src/stages/engine.rs:724-728`); the Lean ledger prices them as one
node. The prover's values after the rounds draw nothing.

The premise `claims` is needed: with no claim and no member, the coefficient vector is empty and
draws nothing.
`crates/binary-jolt-verifier/src/stages/engine.rs::verify`,
`crates/binary-jolt-verifier/src/stages/mod.rs::append_output_values` -/
theorem hostBatch_pricedByNodeCount (shape : NativeShape) (shapes : List MemberShape)
    (claims : 0 < shape.claimCount) :
    PricedByNodeCount (1 + hostRounds shape shapes) (hostProtocolSpec shape shapes) := by
  have many : ¬ Subsingleton (Fin (shape.claimCount + shapes.length) → F128) := by
    rw [subsingleton_vector_iff]
    omega
  have coefficients :
      PricedByNodeCount 1
        (Batching.combineClaimsProtocolSpec (Fin (shape.claimCount + shapes.length) → F128)) :=
    PricedByNodeCount.challenge many PricedByNodeCount.done
  have terminal : PricedByNodeCount 0 (hostTerminalProtocolSpec shape shapes) :=
    PricedByNodeCount.message fun _ => PricedByNodeCount.message fun _ => PricedByNodeCount.done
  have rounds := PricedByNodeCount.append
    (scheduledRounds_pricedByNodeCount (hostDegreeBound shape shapes)
      (degreeLeftOf (degreeSchedule shape shapes)) (hostRounds shape shapes)) fun _ => terminal
  rw [Nat.add_zero] at rounds
  exact PricedByNodeCount.append coefficients fun _ => rounds

/-- **The rows of the outer batch after the front**: the F2 draw of `groups`, the batching draw of
`count` coefficients, the hosted rounds of `members`, then the terminal check and the absorb of
the outputs.
`crates/binary-jolt-verifier/src/verifier/outer.rs::verify_outer_stream` -/
def outerBatchEvents (t : ℕ) (groups : List ChallengeGroup) (count : ℕ)
    (members : List (List ℕ)) (closure : Ledger.Epoch1.Closure) : List Ledger.Full.Event :=
  lift (Ledger.Epoch1.draw .f2 (.phase 1) [groups] ++
    Ledger.Epoch1.plainLinear (.batching .outer) (1 + count) ++
    Ledger.Epoch1.sumcheck ⟨.outer, .binary, 6 + t, 3, members, [], []⟩ ++
    Ledger.Epoch1.exit .outer closure)

/-- **The F2 draw and the outer batch are exactly priced by their rows.** The F2 phase is one
vector of the coordinates of `groups`: $\tau$ and the products' points. It takes one row, or none
when it draws nothing. The batch takes one row for its coefficients and one per hosted round.

* `lengths` says that the members' windows are the ledger's member degree lists, by length:
  the sparse and auxiliary members of the front, then the products, as Rust lists the hosts.

The number of batching coefficients does not matter: the ledger's plain draw is one row for any
positive count.
`crates/binary-jolt-verifier/src/stages/spartan/lane/verify.rs::draw_outer`,
`crates/binary-jolt-verifier/src/stages/engine.rs::verify` -/
theorem outerBatch_exactlyPricedBy (t : ℕ) (groups : List ChallengeGroup) (count : ℕ)
    (members : List (List ℕ)) (closure : Ledger.Epoch1.Closure) (shapes : List MemberShape)
    (lengths : members.map List.length = shapes.map MemberShape.windowLength) :
    ExactlyPricedBy (outerBatchEvents t groups count members closure)
      (OracleProtocolSpec.challenge (Fin (coordinates groups) → F128)
        (hostProtocolSpec (outerShape t) shapes)) := by
  unfold outerBatchEvents
  simp only [Ledger.Full.lift_append, List.append_assoc]
  refine ExactlyPricedBy.challenge ?_ (hostBatch_pricedByNodeCount (outerShape t) shapes
    Nat.one_pos _ ?_)
  · rw [length_ledgerNodes_lift, Ledger.Epoch1.draw,
      length_nodes_fieldDraw _ _ (show (Ledger.Epoch1.Guard.phase 1).priced = true from rfl),
      drawWidth_challenge]
    by_cases zero : coordinates groups = 0
    · rw [ite_eq_left zero, ite_eq_left ((subsingleton_vector_iff F128 _).2 zero)]
    · rw [ite_eq_right zero,
        ite_eq_right fun single => zero ((subsingleton_vector_iff F128 _).1 single)]
  · rw [ledgerNodes_append, ledgerNodes_append, List.length_append, List.length_append,
      length_ledgerNodes_plainLinear, length_ledgerNodes_exit, length_ledgerNodes_lift,
      length_nodes_hostedSumcheck,
      ← hostRounds_eq_hostedLength (outerShape t) 3 shapes members lengths,
      ite_eq_right (show ¬ 1 + count = 0 by omega), Nat.add_zero]

/-! ### The sparse prologue -/

/-- **A covered draw has no node.** The nonce of its phase prices it. -/
theorem length_nodes_coveredDraw (site : Ledger.Epoch1.Site) (groups : List ChallengeGroup) :
    ((Ledger.Epoch1.draw site .covered [groups]).flatMap Ledger.Epoch1.Event.nodes).length = 0 := by
  unfold Ledger.Epoch1.draw Ledger.Epoch1.fieldDraw
  split_ifs <;> simp [Ledger.Epoch1.Event.nodes, Ledger.Epoch1.Squeeze.nodes,
    Ledger.Epoch1.Guard.priced]

/-- **The sparse prologue takes one node, or none when it draws nothing.** The nonce row prices
the sparse and auxiliary coefficients together. The draws themselves are covered by it and have
no row. -/
theorem length_ledgerNodes_sparseEvents (front : FrontShape) :
    (ledgerNodes (lift front.sparseEvents)).length =
      if coordinates front.prologueGroups = 0 then 0 else 1 := by
  rw [length_ledgerNodes_lift]
  unfold FrontShape.sparseEvents
  have auxiliary : ((if front.auxiliary then
      .check .auxiliaryTerms ::
        Ledger.Epoch1.draw .auxiliaryCoefficients .covered [front.auxiliaryGroups]
      else []).flatMap Ledger.Epoch1.Event.nodes).length = 0 := by
    split
    · rw [List.flatMap_cons, List.length_append, length_nodes_coveredDraw]
      rfl
    · rfl
  simp only [List.flatMap_append, List.length_append, auxiliary, length_nodes_coveredDraw]
  by_cases zero : coordinates front.prologueGroups = 0 <;>
    simp [zero, Ledger.Epoch1.Event.nodes]

/-- **The sparse prologue is exactly priced by its rows.** The protocol draws the `n` sparse and
auxiliary coefficients as one vector, and the ledger's nonce row prices it.

* `count` says that the prologue draws a coefficient exactly when the groups of its nonce have a
  coordinate.

`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::outer_stream`,
`crates/binary-jolt-verifier/src/bitz/sparse.rs::SparsePrologue::verify` -/
theorem sparseEvents_exactlyPricedBy (front : FrontShape) (n : ℕ)
    (count : n = 0 ↔ coordinates front.prologueGroups = 0) :
    ExactlyPricedBy (lift front.sparseEvents) (Integer.Records.sparseDrawProtocolSpec n) := by
  cases n with
  | zero =>
    refine exactlyPricedBy_done.of_length_eq ?_
    rw [length_ledgerNodes_sparseEvents, ite_eq_left (count.1 rfl)]
    rfl
  | succ m =>
    have many : ¬ Subsingleton (Fin (m + 1) → Integer.Records.SparseField) := by
      rw [subsingleton_vector_iff]
      exact Nat.add_one_ne_zero m
    refine PricedByNodeCount.challenge many PricedByNodeCount.done _ ?_
    rw [length_ledgerNodes_sparseEvents,
      ite_eq_right fun zero => Nat.add_one_ne_zero m (count.2 zero)]

/-! ### The stage -/

/-- **The outer stage's rows are the front's prologue, then the batch's rows.** -/
theorem outerEvents_eq (full : FullShape) :
    full.outerEvents = lift ((full.front.map FrontShape.sparseEvents).getD []) ++
      outerBatchEvents full.base.logT full.base.f2Groups full.outerMembers.length
        full.outerMembers (full.base.closure .outer) := by
  simp only [FullShape.outerEvents, outerBatchEvents, Ledger.Epoch1.ReplayShape.exit,
    Ledger.Full.lift_append, List.append_assoc]

/-- **Spartan's outer stage is exactly priced by its ledger rows.** The protocol runs the front's
prologue `prologue`, then the F2 draw and the hosted batch with the members `shapes`.

* `front` says that the prologue rows price `prologue` exactly. Without a front both are empty
  (`exactlyPricedBy_done`). With a BitZ front, `sparseEvents_exactlyPricedBy` gives it.
* `lengths` says that the members' windows have the lengths of the ledger's outer members.

`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::outer_stream` -/
theorem outerEvents_exactlyPricedBy (full : FullShape) {prologue : OracleProtocolSpec}
    (front : ExactlyPricedBy (lift ((full.front.map FrontShape.sparseEvents).getD [])) prologue)
    (shapes : List MemberShape)
    (lengths : full.outerMembers.map List.length = shapes.map MemberShape.windowLength) :
    ExactlyPricedBy full.outerEvents
      (prologue.append fun _ => OracleProtocolSpec.challenge
        (Fin (coordinates full.base.f2Groups) → F128)
        (hostProtocolSpec (outerShape full.base.logT) shapes)) := by
  rw [outerEvents_eq]
  exact ExactlyPricedBy.append front fun _ =>
    outerBatch_exactlyPricedBy _ _ _ _ _ shapes lengths

/-- Without products, the F2 phase draws $\tau$ alone, over $6 + t$ coordinates. -/
theorem coordinates_f2Groups (base : Ledger.Epoch1.ReplayShape) (products : base.products = []) :
    coordinates base.f2Groups = 6 + base.logT := by
  rw [Ledger.Epoch1.ReplayShape.f2Groups, products, List.zipIdx_nil, List.flatMap_nil,
    List.append_nil, coordinates_group]
  rfl

/-- **Without a front or products, the outer stage is the epoch-1 outer batch, exactly priced.**
The F2 draw is $\tau$ alone, and the batch has no member. This is the protocol of the step that the
full configuration runs at `spartanOuter` without an M reservation
(`Schedule.Unreserved.outerStep`).
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::outer_stream` -/
theorem outerEvents_exactlyPricedBy_indexed (full : FullShape) (front : full.front = none)
    (products : full.base.products = []) :
    ExactlyPricedBy full.outerEvents (Epoch1.IndexedOuter.wire full.base.logT) := by
  have members : full.outerMembers = [] := by
    simp only [FullShape.outerMembers, front, products, Option.map_none, Option.getD_none,
      List.map_nil, List.append_nil]
  have batch := outerBatch_exactlyPricedBy full.base.logT full.base.f2Groups
    full.outerMembers.length full.outerMembers (full.base.closure .outer) []
    (by rw [members]; rfl)
  rw [coordinates_f2Groups _ products] at batch
  rw [outerEvents_eq, front]
  simpa only [Option.map_none, Option.getD_none, Ledger.Full.lift_nil, List.nil_append] using batch

end BinaryJoltQed.Piop.Composition.Full
