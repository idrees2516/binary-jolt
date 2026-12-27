import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.CycleRows
import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.NodeCounts
import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.CycleJoinStep

/-!
# The ledger's rows of `router.cycles` and the join's price at them

The ledger's rows of `router.cycles` are `FullShape.routerCyclesRows`: the link phase, the
batching, the cycle Sum-check and its exit. They hold no row of the slot batch or of
`memory.value`, which Rust runs at other stages (`JoinRows.lean`). The scheduled host runs the
configured join alone at these rows (`Schedule.JoinSlots.joinStep`). Its pricing premise is
`CycleRowsPriceJoin`, which `FullShape.routerCyclesRows_priceJoin` proves at these rows.

## Main definitions

* `FullShape.routerCyclesRows`: the ledger's rows of `router.cycles`.
* `CycleRowsPriceJoin`: rows that price the configured join exactly, at no less than its errors.

## Main results

* `FullShape.cycleHostRows_eq`: the host's cycle rows are those of `router.cycles`, then the
  crossing weights.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive
open BinaryJoltQed.Piop.Binary (CycleStage)
open Ledger.Full (FullShape)
open scoped ENNReal

/-! ### The ledger's rows of `router.cycles` -/

/-- **The ledger's rows of `router.cycles`.** The link phase, the absorb of the cycle inputs
when some port or crossing sends them, the batching, the cycle Sum-check and its exit. The
crossing weights that follow belong to the stage `crossing.weights`.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` (the call of
`cycle_batch`) -/
def FullShape.routerCyclesRows (full : FullShape) : List Ledger.Epoch1.Event :=
  Ledger.Epoch1.draw .link (.phase 1) [full.linkGroups] ++
    (if full.ports.isEmpty && full.base.crossings.isEmpty then [] else [.absorb .cycleInputs]) ++
    Ledger.Epoch1.plainLinear (.batching .cycles) (5 + full.cycleMembers.length) ++
    Ledger.Epoch1.sumcheck ⟨.cycles, .binary, full.base.logT, 5, full.cycleMembers, [], []⟩ ++
    full.base.exit .cycles

/-- **The host's cycle rows are those of `router.cycles`, then the crossing weights.**
`verifier/lanes.rs::RouterSession::read_cycles` (the straddle bind) -/
theorem FullShape.cycleHostRows_eq (full : FullShape) :
    FullShape.cycleHostRows full = FullShape.routerCyclesRows full ++
      Ledger.Epoch1.plainLinear .straddleWeights full.base.crossings.length :=
  rfl

/-! ### The join's price at its rows -/

section Price

variable {O : OracleBundle} (stage : CycleStage O)

/-- **Rows that price the configured join exactly, at no less than the join's errors.** `exact`
says that the rows price every draw of the join and every path uses all of them. `errors` says
that each draw's row charges at least the join's own error at that draw: `linkError` for the
link draw, then the batch core's errors.

How to read it: this is the pricing premise of the join's step.
`FullShape.routerCyclesRows_priceJoin` proves it for `FullShape.routerCyclesRows` when the join
has the ledger's dimensions (`CycleShapeMatch`) and its link error is at most the link row's price.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::cycle_batch` -/
structure CycleRowsPriceJoin (linkError : ℝ≥0∞) (rows : List Ledger.Full.Event) : Prop where
  /-- The rows price the join exactly. -/
  exact : ExactlyPricedBy rows stage.spec
  /-- Each draw's row charges at least the join's own error at that draw. -/
  errors : ∀ c, Router.Cycles.configuredRoundError stage.admitted.logT linkError stage.phase
    stage.batch.count stage.batch.Opening c ≤ ledgerError rows stage.spec c

end Price

end BinaryJoltQed.Piop.Composition.Full
