import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.KeccakNative
import BinaryJoltQed.Piop.Integer.Exponent.Chains.Stream
import BinaryJoltQed.Piop.Ledger.Proofs.Full.KeccakTicks

/-!
# The priced draws of a shared tick

A shared tick batches one BitZ layer and one Keccak layer into one Sum-check. This file counts
the priced draws of the tick from its batched rounds on, and compares them with the ledger's rows
of the tick after its product row (`Ledger.Full.tickEvents`). They match row for row
(`sharedTickRoundRows_exactlyPricedBy`).

Rust draws the Keccak product point and the two batching coefficients with no message between
them, and the ledger lists one product row for the three field elements. So the verifier's tick
draws them as one challenge (`Chains.mergedTick`). `Addon/MergedTickDraws.lean` prices that
draw and the whole tick.

## Main definitions

* `sharedTickRoundRows`: the ledger rows of a shared tick after the product row.

## Main results

* `scheduledRounds_pricedByNodeCount`: `n` scheduled Sum-check rounds take `n` nodes.
* `sharedTickRoundRows_exactlyPricedBy`: the joint window, the BitZ child draw and `β`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor Interaction.TwoParty.Lens
open Verifier.Transcript (F128)
open Chains (Layer tickSumcheckSpec tickRounds)
open Ledger.Full (KeccakShape tickEvents tickPartnerEvents keccakBetaEvents keccakProductEvents
  sharedDegrees)

variable {O : OracleBundle} {X Y : Type}

/-! ### The draws of a tick -/

/-- **`n` scheduled Sum-check rounds take `n` nodes.** Each round is a prover message, then one
field element from the verifier. The degree of each round does not matter here. -/
theorem scheduledRounds_pricedByNodeCount (bound : ℕ) (degreeLeft : ℕ → ℕ) :
    ∀ n : ℕ, PricedByNodeCount n (Hosted.scheduledSumcheckProtocolSpec bound degreeLeft n)
  | 0 => PricedByNodeCount.done
  | n + 1 => by
    have round : PricedByNodeCount 1
        (Hosted.scheduledCodec bound (degreeLeft n)).roundProtocolSpec :=
      PricedByNodeCount.message fun _ =>
        PricedByNodeCount.challenge (not_subsingleton F128) PricedByNodeCount.done
    have all : PricedByNodeCount (1 + n)
        (Hosted.scheduledSumcheckProtocolSpec bound degreeLeft (n + 1)) :=
      PricedByNodeCount.append round fun _ => scheduledRounds_pricedByNodeCount bound degreeLeft n
    rwa [Nat.add_comm] at all

/-- **The draws of a tick from its batched rounds on.** The batched rounds take one node each.
The two reports are prover messages and take none. The two closings take `c` and `d`. -/
theorem tickSumcheckSpec_pricedByNodeCount {u : Layer O X} {v : Layer O Y} {c d : ℕ}
    (closeFirst : PricedByNodeCount c u.closeSpec) (closeSecond : PricedByNodeCount d v.closeSpec) :
    PricedByNodeCount (tickRounds u v + c + d) (tickSumcheckSpec u v) := by
  have whole : PricedByNodeCount (tickRounds u v + (0 + (c + d))) (tickSumcheckSpec u v) :=
    PricedByNodeCount.append (scheduledRounds_pricedByNodeCount _ _ _) fun _ =>
      PricedByNodeCount.append
        (PricedByNodeCount.message fun _ => PricedByNodeCount.message fun _ =>
          PricedByNodeCount.done)
        fun _ => PricedByNodeCount.append closeFirst fun _ => closeSecond
  rwa [Nat.zero_add, ← Nat.add_assoc] at whole

/-! ### The ledger's rows of a shared tick -/

/-- **The ledger rows of a shared tick after the product row.** The joint window of the batched
rounds, the absorbs and the tick check, the BitZ child draw, then `β`. The window has degree 5
while the BitZ layer runs and 3 after it (`sharedDegrees`).
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::Tick::verify` -/
def sharedTickRoundRows {bits : ℕ} (schedule : Integer.ExponentSchedule bits)
    (keccak : KeccakShape) (bitz layer : ℕ) : List Ledger.Full.Event :=
  Ledger.Full.sumcheck ⟨.tick bitz, sharedDegrees (schedule.parentVars bitz) keccak.layerRounds⟩ ++
    ([.base (.absorb (.exponentChildren bitz)), .absorb (.keccakTerminals layer),
      .check (.tickProduct bitz)] : List Ledger.Full.Event) ++
    tickPartnerEvents bitz ++ keccakBetaEvents layer

/-- **A shared tick's rows are the product row, then the rows after it.** -/
theorem tickEvents_shared_eq {bits : ℕ} (schedule : Integer.ExponentSchedule bits)
    (keccak : KeccakShape) (bitz layer : ℕ) :
    tickEvents schedule keccak (some bitz) (some layer) =
      keccakProductEvents layer true ++ sharedTickRoundRows schedule keccak bitz layer := by
  rw [Ledger.Full.tickEvents_shared, sharedTickRoundRows]
  simp only [List.append_assoc]

/-- **The rows after the product row have one node per batched round, and two more.** The two
more are the BitZ child draw and `β`. -/
theorem length_ledgerNodes_sharedTickRoundRows {bits : ℕ}
    (schedule : Integer.ExponentSchedule bits) (keccak : KeccakShape) (bitz layer : ℕ) :
    (ledgerNodes (sharedTickRoundRows schedule keccak bitz layer)).length =
      max (schedule.parentVars bitz) keccak.layerRounds + 2 := by
  simp only [sharedTickRoundRows, ledgerNodes_append, List.length_append,
    length_ledgerNodes_sumcheck]
  have degrees : (sharedDegrees (schedule.parentVars bitz) keccak.layerRounds).length =
      max (schedule.parentVars bitz) keccak.layerRounds := by
    simp [sharedDegrees]
  rw [← degrees]
  rfl

/-- **A shared tick has three ledger nodes more than batched rounds.** They are the product row,
the BitZ child draw and `β`. -/
theorem length_ledgerNodes_tickEvents_shared {bits : ℕ}
    (schedule : Integer.ExponentSchedule bits) (keccak : KeccakShape) (bitz layer : ℕ) :
    (ledgerNodes (tickEvents schedule keccak (some bitz) (some layer))).length =
      max (schedule.parentVars bitz) keccak.layerRounds + 3 := by
  rw [tickEvents_shared_eq, ledgerNodes_append, List.length_append,
    length_ledgerNodes_sharedTickRoundRows]
  show 1 + _ = _
  omega

/-! ### The shared tick against its rows -/

/-- **The tick from its batched rounds on is exactly priced by the rows after the product row.**
Batched round `j` takes round `j` of the joint window. The BitZ closing takes the child draw.
The Keccak closing takes `β`.

The premises fix the shape of the two layers:
* the BitZ layer has `parentVars bitz` rounds, and the Keccak layer `layerRounds`;
* each closing draws one priced challenge, the BitZ child selector and `β`.
`crates/binary-jolt-verifier/src/chains.rs::Tick::shared_degrees` -/
theorem sharedTickRoundRows_exactlyPricedBy {bits : ℕ} (schedule : Integer.ExponentSchedule bits)
    (keccak : KeccakShape) (bitz layer : ℕ) {u : Layer O X} {v : Layer O Y}
    (roundsFirst : u.rounds = schedule.parentVars bitz) (roundsSecond : v.rounds = keccak.layerRounds)
    (closeFirst : PricedByNodeCount 1 u.closeSpec) (closeSecond : PricedByNodeCount 1 v.closeSpec) :
    ExactlyPricedBy (sharedTickRoundRows schedule keccak bitz layer) (tickSumcheckSpec u v) := by
  refine tickSumcheckSpec_pricedByNodeCount closeFirst closeSecond _ ?_
  rw [length_ledgerNodes_sharedTickRoundRows, tickRounds, roundsFirst, roundsSecond]

end BinaryJoltQed.Piop.Composition.Full
