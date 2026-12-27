import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.KeccakExchanges
import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.NodeCounts
import BinaryJoltQed.Piop.Keccak.ArkLib.ProtocolSpec
import BinaryJoltQed.Piop.Keccak.Concrete.Params
import BinaryJoltQed.Piop.Keccak.Link.Split

/-!
# Exact pricing of the native Keccak GKR exchange

When no tick is shared, Xkeccak runs its GKR as one exchange of its own. The verifier draws the
low instance coordinates (the routing). The prover sends each partition's output lanes and flags,
and the verifier draws the partition coordinate when both partitions are occupied (the
statement). The Keccak GKR follows: its head, 12 layers and tail. The prover then sends the
boundary splits (the finish). This file prices that exchange exactly by its ledger rows,
`KeccakShape.nativeEvents`.

The GKR's own protocol is `Piop.Keccak.keccakGkrProtocolSpec`, on the GKR shape of the joint
statement (`Piop.Keccak.Link.gkrShape`). Its product point is drawn from `params.productPoints`.
That set must have two elements, or the draw would take no row.

## Main definitions

* `keccakRoutingProtocolSpec`, `keccakStatementProtocolSpec`, `keccakFinishProtocolSpec`: the
  phases around the GKR.
* `keccakNativeProtocolSpec`: the whole exchange.
* `keccakGkrRows`: the ledger rows of the GKR itself.

## Main results

* `nativeEvents_eq`: the exchange's rows are the rows of its phases in order.
* `keccakLayer_exactlyPricedBy`: each of the 12 layers is exactly priced by its rows.
* `ledgerNodes_keccakTailEvents`: the tail's nodes, with the selector loss on the last round of
  each slot window.
* `keccakNative_exactlyPricedBy`: the whole exchange is exactly priced by `nativeEvents`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor Interaction.TwoParty.Lens
open Verifier.Transcript (F128)
open Ledger (ChallengeGroup GroupKind group)
open Ledger.Full (KeccakShape keccakHeadEvents keccakTailEvents keccakFinishEvents keccakDepth)
open Piop.Keccak (Params)
open Piop.Keccak.Link (gkrShape NativeOutputs SplitTargets)

/-! ### The protocol of the exchange -/

/-- **The routing.** The verifier draws the low instance coordinates, `low` field elements, in one
phase. `crates/binary-jolt-verifier/src/stages/link/keccak.rs::Routing::joint` -/
abbrev keccakRoutingProtocolSpec (keccak : KeccakShape) : OracleProtocolSpec :=
  OracleProtocolSpec.challenge (Fin keccak.low → F128) OracleProtocolSpec.done

/-- **The statement.** The prover sends each partition's 25 output lanes and 2 output flags. The
verifier then draws the partition coordinate, one field element when both partitions are
occupied. With one partition the vector is empty: it has one value and draws nothing.
`crates/binary-jolt-verifier/src/stages/link/keccak/stream.rs::Routing::read_statement`,
`crates/binary-jolt-verifier/src/stages/link/keccak.rs::Routing::native_statement` -/
abbrev keccakStatementProtocolSpec (keccak : KeccakShape) : OracleProtocolSpec :=
  OracleProtocolSpec.message (NativeOutputs keccak) fun _ =>
    OracleProtocolSpec.challenge (Fin keccak.top.toNat → F128) OracleProtocolSpec.done

/-- **The finish.** The prover sends the boundary splits. The verifier absorbs and checks them and
draws nothing. `stages/link/keccak/stream.rs::NativeStatement::finish` -/
abbrev keccakFinishProtocolSpec (keccak : KeccakShape) : OracleProtocolSpec :=
  OracleProtocolSpec.message (SplitTargets keccak) fun _ => OracleProtocolSpec.done

/-- **The native Keccak GKR exchange.** The routing, the statement, the Keccak GKR on the joint
statement's shape, then the finish.

`params` fixes the GKR's packing and its product point set. Rust uses
`Piop.Keccak.Concrete.ghashParams`.
`crates/binary-jolt-verifier/src/stages/link/keccak/framework.rs:199`
(`KeccakChain::verify_native_stream`),
`crates/binary-jolt-verifier/src/stages/link/keccak/stream.rs::Routing::verify_stream` -/
def keccakNativeProtocolSpec (params : Params F128) (keccak : KeccakShape) : OracleProtocolSpec :=
  FreeM.append (keccakRoutingProtocolSpec keccak) fun _ =>
    FreeM.append (keccakStatementProtocolSpec keccak) fun _ =>
      FreeM.append (Piop.Keccak.keccakGkrProtocolSpec params (gkrShape keccak)) fun _ =>
        keccakFinishProtocolSpec keccak

/-! ### The rows of the exchange -/

/-- **The ledger rows of the Keccak GKR itself.** The head, the 12 layers alone, then the tail.
`crates/binary-jolt-keccak-gkr/src/schedule.rs::gkr_phases_with_ticks` -/
def keccakGkrRows (keccak : KeccakShape) : List Ledger.Full.Event :=
  keccakHeadEvents ++ (List.range keccakDepth).flatMap keccak.layerEvents ++ keccakTailEvents

/-- **The exchange's rows are the rows of its phases in order.** The routing, the statement, the
GKR's rows, then the finish. Each part is the row list that its pricing theorem names. -/
theorem nativeEvents_eq (keccak : KeccakShape) :
    keccak.nativeEvents =
      keccak.routingEvents ++
        (keccak.statementEvents ++ (keccakGkrRows keccak ++ keccakFinishEvents)) := by
  simp only [KeccakShape.nativeEvents, keccakGkrRows, List.append_assoc]

/-- **A window of rounds has one node per round.** -/
theorem length_ledgerNodes_sumcheck (window : Ledger.Full.Window) :
    (ledgerNodes (Ledger.Full.sumcheck window)).length = window.degrees.length := by
  unfold Ledger.Full.sumcheck
  split_ifs with empty
  · rw [List.isEmpty_iff.1 empty]
    rfl
  · simp [ledgerNodes, Ledger.Full.Event.nodes, Ledger.Full.Window.nodes]

/-! ### The phases around the GKR -/

/-- **The routing is exactly priced by its row.** The row is one phase of `low` coordinates. -/
theorem keccakRouting_exactlyPricedBy (keccak : KeccakShape) :
    ExactlyPricedBy keccak.routingEvents (keccakRoutingProtocolSpec keccak) := by
  have draw := exactlyPricedBy_vectorDraw .keccakLow (guard := .phase 1)
    (group (.doublePoint keccak.low) 0) rfl exactlyPricedBy_done
  rw [coordinates_group, List.append_nil] at draw
  exact draw

/-- **The statement is exactly priced by its rows.** The absorb of the outputs has no node. The
partition coordinate has one node when both partitions are occupied, and none otherwise. -/
theorem keccakStatement_exactlyPricedBy (keccak : KeccakShape) :
    ExactlyPricedBy keccak.statementEvents (keccakStatementProtocolSpec keccak) := by
  unfold KeccakShape.statementEvents
  refine ExactlyPricedBy.message fun _ =>
    ExactlyPricedBy.of_nodes_eq (ledgerNodes_absorb_cons _ _).symm ?_
  cases top : keccak.top
  · rw [ite_eq_right Bool.false_ne_true]
    have width : (ledgerNodes []).length =
        drawWidth oracleRoles (OraclePos.challenge (Fin (false.toNat) → F128)) := by
      rw [drawWidth_challenge, ite_eq_left ((subsingleton_vector_iff F128 false.toNat).2 rfl)]
      rfl
    exact ExactlyPricedBy.challenge width exactlyPricedBy_done
  · rw [ite_eq_left rfl]
    have draw := exactlyPricedBy_vectorDraw .keccakTop (guard := .phase 1)
      (group (.doublePoint 1) 0) rfl exactlyPricedBy_done
    rw [coordinates_group, List.append_nil] at draw
    exact draw

/-- **The finish is exactly priced by its rows.** Its absorb and check have no node. -/
theorem keccakFinish_exactlyPricedBy (keccak : KeccakShape) :
    ExactlyPricedBy keccakFinishEvents (keccakFinishProtocolSpec keccak) := by
  exact ExactlyPricedBy.message fun _ =>
    ExactlyPricedBy.of_length_eq (e := []) (e' := keccakFinishEvents) rfl exactlyPricedBy_done

/-! ### Counts of the GKR's building blocks -/

/-- **The GKR's layer has the ledger's rounds.** The joint statement's shape has `n - 3` pack and
segment rounds and 11 position rounds, `n + 8` in all for the instance exponent `n`.
`crates/binary-jolt-keccak-gkr/src/shape.rs::Shape::layer_rounds` -/
theorem gkrShape_yVars_add_localVars (keccak : KeccakShape) :
    (gkrShape keccak).yVars + Piop.Keccak.localVars = keccak.layerRounds := by
  have slot := Piop.Keccak.Link.gkrShape_slotLog keccak
  have nine := Piop.Keccak.Link.nine_le_instanceLog keccak
  simp only [Piop.Keccak.Shape.slotLog] at slot
  show (keccak.instanceLog - 4) + (gkrShape keccak).segLog + 11 = keccak.instanceLog + 8
  omega

/-- **`n` sum-check rounds take `n` nodes.** Each round is a prover message, then one field
element from the verifier. -/
theorem rounds_pricedByNodeCount (M : Type) (n : ℕ) :
    PricedByNodeCount n (Piop.Keccak.roundsProtocolSpec M F128 n) := by
  have round : ∀ _ : ℕ, PricedByNodeCount 1 (Piop.Keccak.roundProtocolSpec M F128) := fun _ =>
    PricedByNodeCount.message fun _ =>
      PricedByNodeCount.challenge (not_subsingleton F128) PricedByNodeCount.done
  have all := PricedByNodeCount.repeat round n PricedByNodeCount.done
  rw [Nat.mul_one, Nat.add_zero] at all
  exact all

/-- **A vector of prover values takes no node.** -/
theorem values_pricedByNodeCount (n : ℕ) :
    PricedByNodeCount 0 (Piop.Keccak.valuesProtocolSpec F128 n) := by
  cases n with
  | zero => exact PricedByNodeCount.done
  | succ n => exact PricedByNodeCount.message fun _ => PricedByNodeCount.done

/-! ### The GKR -/

/-- **The head is exactly priced by its row.** The segment point and the lane point are one
draw of six coordinates, the initial vector row. -/
theorem keccakHead_exactlyPricedBy (keccak : KeccakShape) :
    ExactlyPricedBy keccakHeadEvents (Piop.Keccak.headProtocolSpec (gkrShape keccak) F128) := by
  have many : ¬ Subsingleton (Piop.Keccak.HeadChallenges (gkrShape keccak) F128) := by
    intro single
    have lanes := congrArg (fun x : Piop.Keccak.HeadChallenges (gkrShape keccak) F128 => x.2 0)
      (single.elim (fun _ => 0, fun _ => 0) (fun _ => 0, fun _ => 1))
    exact zero_ne_one lanes
  exact PricedByNodeCount.challenge many PricedByNodeCount.done keccakHeadEvents rfl

/-- **Each layer is exactly priced by its rows**, for every layer index. The product point is the
product row. Each pack, segment and position round is one round of the layer's window. `β` is
the last row.

The premise `points` is needed: a product point set with one element draws nothing.
`crates/binary-jolt-keccak-gkr/src/schedule.rs::gkr_phases_with_ticks` -/
theorem keccakLayer_exactlyPricedBy (params : Params F128)
    (points : 1 < params.productPoints.card) (keccak : KeccakShape) (layer : ℕ) :
    ExactlyPricedBy (keccak.layerEvents layer)
      (Piop.Keccak.layerProtocolSpec params (gkrShape keccak)) := by
  have many : ¬ Subsingleton params.productPoints := by
    intro single
    obtain ⟨a, ha, b, hb, ne⟩ := Finset.one_lt_card.1 points
    exact ne (congrArg Subtype.val (single.elim ⟨a, ha⟩ ⟨b, hb⟩))
  have opening : PricedByNodeCount 1 (Piop.Keccak.openLayerProtocolSpec params) :=
    PricedByNodeCount.message fun _ => PricedByNodeCount.challenge many PricedByNodeCount.done
  have closing : PricedByNodeCount 1 (Piop.Keccak.closeLayerProtocolSpec F128) :=
    PricedByNodeCount.message fun _ =>
      PricedByNodeCount.challenge (not_subsingleton F128) PricedByNodeCount.done
  have whole := PricedByNodeCount.append opening fun _ =>
    PricedByNodeCount.append (rounds_pricedByNodeCount (Fin 2 → F128) (gkrShape keccak).yVars)
      fun _ => PricedByNodeCount.append
        (rounds_pricedByNodeCount (Fin 3 → F128) Piop.Keccak.localVars) fun _ => closing
  refine whole _ ?_
  have rounds := gkrShape_yVars_add_localVars keccak
  have count : (ledgerNodes (keccak.layerEvents layer)).length = 1 + keccak.layerRounds + 1 := by
    simp only [KeccakShape.layerEvents, ledgerNodes_append, List.length_append,
      length_ledgerNodes_sumcheck, List.length_replicate]
    rfl
  omega

/-- **The tail's nodes, as the ledger lists them.** The 6 middle slot rounds, the 4 low and 6
input slot rounds, then the slice vector at loss 6.

The last round of each slot window carries loss 3, one more than its degree. That round draws
the segment selector of a boundary opening, coordinate 5 of the slot point. The split check
fixes the opening's input target only when the selector is not 1. The extra unit of loss charges
the selector landing on 1 (`Ledger.Full.Window.selectorLoss`).
`crates/binary-jolt-keccak/src/schedule.rs::challenge_policy` -/
theorem ledgerNodes_keccakTailEvents :
    ledgerNodes keccakTailEvents =
      (List.range 6).map (fun i => (⟨.round .keccakMiddle i,
          .base (.binary (if i = 5 then 3 else 2))⟩ : Ledger.Full.Node)) ++
        (List.range 10).map (fun i => (⟨.round .keccakInputs i,
          .base (.binary (if i = 9 then 3 else 2))⟩ : Ledger.Full.Node)) ++
        [⟨.draw .keccakSlices, .base (.binary 6)⟩] := by
  rfl

/-- **The tail is exactly priced by its rows.** Each middle, low and input slot round is one
round of a slot window, the selector rounds included. The slice point is the slice row.
`crates/binary-jolt-keccak-gkr/src/schedule.rs::gkr_phases_with_ticks` -/
theorem keccakTail_exactlyPricedBy (keccak : KeccakShape) :
    ExactlyPricedBy keccakTailEvents (Piop.Keccak.tailProtocolSpec (gkrShape keccak) F128) := by
  have slot := Piop.Keccak.Link.gkrShape_slotLog keccak
  have middle : (gkrShape keccak).middleRoundCount = 6 := by
    have two : 1 < (gkrShape keccak).segments := by
      show 1 < 24 / 12
      decide
    rw [Piop.Keccak.Shape.middleRoundCount, ite_eq_left two, slot]
  have many : ¬ Subsingleton (Fin 6 → F128) := fun single =>
    absurd ((subsingleton_vector_iff F128 6).1 single) (by decide)
  have closing : PricedByNodeCount 1 (Piop.Keccak.closeTailProtocolSpec F128) :=
    PricedByNodeCount.message fun _ => PricedByNodeCount.challenge many PricedByNodeCount.done
  have word : PricedByNodeCount (0 + 0) (Piop.Keccak.middleWordProtocolSpec (gkrShape keccak) F128) :=
    PricedByNodeCount.append (values_pricedByNodeCount (gkrShape keccak).middleCount)
      fun _ => PricedByNodeCount.done
  have whole := PricedByNodeCount.append
    (rounds_pricedByNodeCount (Fin 2 → F128) (gkrShape keccak).middleRoundCount) fun _ =>
      PricedByNodeCount.append word fun _ =>
        PricedByNodeCount.append (rounds_pricedByNodeCount (Fin 2 → F128) 4) fun _ =>
          PricedByNodeCount.append
            (rounds_pricedByNodeCount (Fin 2 → F128) (gkrShape keccak).slotLog) fun _ => closing
  refine whole _ ?_
  rw [middle, slot, ledgerNodes_keccakTailEvents]
  simp

/-- **The Keccak GKR is exactly priced by its rows.** The head, the first scalar, the 12 layers
and the tail, each by its own rows. The first scalar is a prover message and takes no row.
`crates/binary-jolt-keccak-gkr/src/verify.rs::verify` -/
theorem keccakGkr_exactlyPricedBy (params : Params F128)
    (points : 1 < params.productPoints.card) (keccak : KeccakShape) :
    ExactlyPricedBy (keccakGkrRows keccak)
      (Piop.Keccak.keccakGkrProtocolSpec params (gkrShape keccak)) := by
  have layers := exactlyPricedBy_repeat
    (fun _ => Piop.Keccak.layerProtocolSpec params (gkrShape keccak)) keccak.layerEvents
    keccakDepth (fun i _ => keccakLayer_exactlyPricedBy params points keccak i)
    (keccakTail_exactlyPricedBy keccak)
  have values : ExactlyPricedBy []
      (Piop.Keccak.valuesProtocolSpec F128 (gkrShape keccak).middleCount) :=
    values_pricedByNodeCount _ [] rfl
  have whole := ExactlyPricedBy.append (keccakHead_exactlyPricedBy keccak) fun _ =>
    ExactlyPricedBy.append values fun _ => layers
  rw [List.nil_append] at whole
  unfold keccakGkrRows
  rw [List.append_assoc]
  exact whole

/-! ### The whole exchange -/

/-- **The native Keccak GKR exchange is exactly priced by its rows.** The routing, the statement,
the GKR and the finish, each by its own rows (`nativeEvents_eq`).

The premise `points` is needed: a product point set with one element draws nothing.
`crates/binary-jolt-verifier/src/stages/link/keccak/framework.rs:199`
(`KeccakChain::verify_native_stream`) -/
theorem keccakNative_exactlyPricedBy (params : Params F128)
    (points : 1 < params.productPoints.card) (keccak : KeccakShape) :
    ExactlyPricedBy keccak.nativeEvents (keccakNativeProtocolSpec params keccak) := by
  rw [nativeEvents_eq]
  exact ExactlyPricedBy.append (keccakRouting_exactlyPricedBy keccak) fun _ =>
    ExactlyPricedBy.append (keccakStatement_exactlyPricedBy keccak) fun _ =>
      ExactlyPricedBy.append (keccakGkr_exactlyPricedBy params points keccak) fun _ =>
        keccakFinish_exactlyPricedBy keccak

/-- **Rust's native Keccak GKR exchange is exactly priced by its rows.** Rust draws the product
point outside the subfield of order $2^{64}$, a set of $2^{128} - 2^{64}$ elements.
`crates/binary-jolt-keccak-gkr/src/transcript.rs::product_point` -/
theorem keccakNative_exactlyPricedBy_ghash (keccak : KeccakShape) :
    ExactlyPricedBy keccak.nativeEvents
      (keccakNativeProtocolSpec Piop.Keccak.Concrete.ghashParams keccak) := by
  refine keccakNative_exactlyPricedBy _ ?_ keccak
  show 1 < Piop.Keccak.Concrete.productPoints.card
  exact lt_of_lt_of_le (by norm_num) Piop.Keccak.Concrete.productPoints_card

end BinaryJoltQed.Piop.Composition.Full
