import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Inputs.Assembly
import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.FrontRows
import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.TickPricing

/-!
# The tail of the Xbigint front, and its ledger rows

After its head (the prime phase and the integer argument), the BitZ front commits the auxiliary
payload and runs the exponent forest
(`crates/binary-jolt-verifier/src/bitz/front.rs:463` and `:391`). With the Keccak GKR and a forest
of at least one layer, the forest runs in shared ticks with the Keccak layers
(`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::Tick::verify`).

This file states the tail's protocol and rows as definitions of the plan's forest, the leaf
sources and the Keccak side of the shared ticks, and proves that the rows price the protocol.

## Main definitions

* `xbigintArithmeticFront`: the ledger's Xbigint front at a shape, without the option.
* `FrontTail`: what the tail reads beyond the ledger's front.
* `FrontTail.ticks`, `FrontTail.spec`, `FrontTail.events`: the shared ticks, the tail's
  protocol and its ledger rows.

## Main results

* `arithmeticFront_eq`: where the shape has an Xbigint front, the ledger's front is
  `xbigintArithmeticFront`.
* `FrontTail.exactlyPricedBy`: the tail's rows price the tail exactly.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine

open Interactive Interaction PFunctor
open Verifier.Transcript (F128)
open Spec.Full.Epoch1 (Shape LedgerInputs)
open Integer (ExponentSchedule LeafSources)
open Ledger.Epoch1 (FrontShape)
open Ledger.Full (FullShape ArithmeticFront KeccakShape lift)
open Piop.Keccak (Params)
open Piop.Keccak.Link (gkrShape)

/-- **The ledger's Xbigint front at a shape**: the front of the shape's joint plan at the
declared M capacities, with the shape's `MULMOD` and `INVMOD` flags. Where the shape has no
Xbigint front it is the empty front; nothing reads it there.
`crates/binary-jolt-verifier/src/statement/bigint.rs::FamilyDescriptor::with_bigint_counts`,
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs::IntegerLayout::from_bigint_plan` -/
def xbigintArithmeticFront (s : Shape) : ArithmeticFront :=
  ⟨{ s.arithmeticInput with capacities := s.core.integerCapacity }, s.bigintOperation false,
    s.bigintOperation true⟩

/-- **Where the shape has an Xbigint front, the ledger's front is `xbigintArithmeticFront`**,
whatever the other ledger parts. -/
theorem arithmeticFront_eq {s : Shape} (runs : s.derivedFacts.xbigintArithmetic = true)
    (parts : Spec.Full.Epoch1.LedgerInputParts) :
    s.arithmeticFront (s.ledgerInputs parts) = some (xbigintArithmeticFront s) := by
  simp only [Shape.arithmeticFront, runs, ite_true]
  rfl

/-- **What the front's tail reads beyond the ledger's front.** The ledger shape `full` gives the
Keccak shape; `front` is the ledger's BitZ front, whose plan has the forest.

* `schedule`: the exponent forest of the plan.
* `sources`: the leaf sources of the forest.
* `params`, `points`: the Keccak GKR's parameters. A product point set with one element draws
  nothing, so it has at least two points.
* `State`, `route`, `steps`, `index`: the shared ticks' sides. Each tick pairs BitZ layer `bitz`,
  with its steps `steps bitz` on the bundle `J`, and Keccak layer `index keccak layer`, which
  reads the Keccak tables through `route keccak`.

`crates/binary-jolt-verifier/src/bitz/front.rs::verify_exponent`,
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::Tick::verify` -/
structure FrontTail (J : OracleBundle) (full : FullShape) (front : FrontShape) where
  /-- The exponent forest of the plan. -/
  schedule : ExponentSchedule front.plan.logBits
  /-- The leaf sources of the forest. -/
  sources : LeafSources
  /-- The Keccak GKR's parameters. -/
  params : Params F128
  /-- The product points are sampled uniformly. -/
  sampleable : SampleableType params.productPoints
  /-- The product point set has at least two points. -/
  points : 1 < params.productPoints.card
  /-- The statements of the BitZ layers in shared ticks. -/
  State : Type
  /-- The Keccak tables on the bundle, at each Keccak shape. -/
  route : (keccak : KeccakShape) → OracleMap J (Piop.Keccak.keccakTables (gkrShape keccak) F128)
  /-- The steps of each BitZ layer. -/
  steps : ∀ bitz, Integer.BitzLayerSteps J State schedule bitz
  /-- The Keccak layer of each shared tick, at each Keccak shape. -/
  index : (keccak : KeccakShape) → ℕ → Fin (gkrShape keccak).depth

namespace FrontTail

variable {J : OracleBundle} {full : FullShape} {front : FrontShape} (T : FrontTail J full front)

/-- **The shared ticks**: the merged ticks of the occupied Keccak shape. Without Keccak no tick
is shared and none runs. -/
def ticks : ℕ → ℕ → OracleProtocolSpec :=
  match full.keccak with
  | some keccak =>
    @mergedTicks _ T.State J T.params T.sampleable T.schedule keccak (T.route keccak) T.steps
      (T.index keccak)
  | none => fun _ _ => OracleProtocolSpec.done

/-- **The tail's protocol**: the auxiliary payload, then the forest, in shared ticks with the
Keccak GKR where both run.
`crates/binary-jolt-verifier/src/bitz/front.rs:463` (the auxiliary commitment),
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_exponent` -/
def spec : OracleProtocolSpec :=
  FreeM.append (Integer.payloadProtocolSpec T.schedule T.schedule.hasAuxiliary) fun _ =>
    frontForestProtocolSpec T.params T.ticks full.keccak T.schedule T.sources

/-- **The tail's ledger rows**: the auxiliary commitment, then the forest's rows, with the Keccak
rows inside the shared ticks. -/
def events (full : FullShape) (front : FrontShape) : List Ledger.Full.Event :=
  lift front.auxiliaryCommitEvents ++ FullShape.frontForestRows full front

/-- **The tail's rows price the tail exactly**, where the plan's forest is the schedule: the
auxiliary commitment by `auxiliaryCommit_exactlyPricedBy`, the forest by
`frontForest_exactlyPricedBy`, with the merged ticks priced by `mergedTicks_sharedTickPriced`. -/
theorem exactlyPricedBy (forest : front.plan.toExponentSchedule = some T.schedule) :
    ExactlyPricedBy (events full front) T.spec :=
  (auxiliaryCommit_exactlyPricedBy front T.schedule T.schedule.hasAuxiliary).append fun _ =>
    frontForest_exactlyPricedBy T.params T.ticks full front T.schedule forest T.sources T.points
      fun keccak on => by
        unfold ticks
        rw [on]
        exact @mergedTicks_sharedTickPriced _ T.State J T.params T.sampleable T.schedule keccak
          (T.route keccak) T.steps (T.index keccak)

end FrontTail

end BinaryJoltQed.Piop.Composition.Full.Spine
