import BinaryJoltQed.Piop.Composition.Full.Interface.Host.Slot.PrefixHandoff
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.NativeSlots

/-!
# The epoch-1 slot handoff at the routing of the epoch-1 trace

`PrefixHandoff` carries the routing's identity and final check (`sums`, `terminal`) because the
slot contents give the gathers but not the routing. For the routing of the epoch-1 trace of a
placement and a native configuration (`Epoch1.Placement.routing`) both are proved
(`Epoch1.Native.placedRouting_initial`, `Epoch1.Native.placedRouting_terminal`). That routing
reads only the native configuration and the placed cells, not the providers the cycle host
registers, so it serves a host with binary products as well. This file builds the handoff at
that routing, so a host that uses it supplies neither fact.

The routing's domain is the admitted trace exponent. The handoff reads it at the join's trace
exponent, so the two must be equal (`logT`); the routing is moved along that equality
(`routingAt`), which keeps both facts.

## Main definitions

* `routingAt`: a routing at an equal trace exponent.
* `Schedule.SlotHandoff.PrefixHandoff.ofSource`: the handoff at the epoch-1 trace routing.

## Main results

* `routingAt_sumsToClaim`, `routingAt_finalValueMatches`: moving a routing keeps its facts.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive
open Verifier.Transcript (F128)
open VirtualOperands (ExitShape)
open Router.Slots.Virtual (Weights RoutedGather VirtualOutput)

/-- **A routing at an equal trace exponent.** -/
def routingAt {B : OracleBundle} {a b : ℕ} (same : a = b)
    (routing : Router.Slots.NativeRouting ⟨a⟩ B) : Router.Slots.NativeRouting ⟨b⟩ B :=
  same ▸ routing

/-- Moving a routing keeps its identity. -/
theorem routingAt_sumsToClaim {B : OracleBundle} {a b : ℕ} (same : a = b)
    {routing : Router.Slots.NativeRouting ⟨a⟩ B} (sums : routing.SumsToClaim) :
    (routingAt same routing).SumsToClaim := by
  subst same
  exact sums

/-- Moving a routing keeps its final check. -/
theorem routingAt_finalValueMatches {B : OracleBundle} {a b : ℕ} (same : a = b)
    {routing : Router.Slots.NativeRouting ⟨a⟩ B} (terminal : routing.FinalValueMatches) :
    (routingAt same routing).FinalValueMatches := by
  subst same
  exact terminal

namespace Schedule.SlotHandoff.PrefixHandoff

variable {admitted} {oracles : Router.Cycles.ConfiguredOracles admitted}
  {view : Reduce.Cycles.TableView admitted oracles.bundle}
  {I σ : Type}

/-- **The epoch-1 slot handoff at the routing of the epoch-1 trace.** The routing is that of
the placement `placement` and the native configuration `native` (`Epoch1.Placement.routing`):
the lane factors of the routed witness at the outer point and the five folds of the committed
cycle sources. Its identity and final check are `Epoch1.Native.placedRouting_initial` and
`Epoch1.Native.placedRouting_terminal`. The other fields are those of `PrefixHandoff`.
`crates/binary-jolt-verifier/src/stages/router/slots/verify.rs::from_upstream` -/
def ofSource (placement : BinaryJoltQed.Piop.Composition.Epoch1.Placement view)
    (native : Memory.Bytecode.NativeConfiguration admitted)
    {d : CycleJoinStage I oracles.bundle σ} (logT : admitted.logT = d.view.logT)
    (exit : ExitShape) (lanesOf : I → σ → Fin 2 → F128) (mixOf : I → σ → Weights)
    (inputOf : d.host.Outer → Router.Slots.Input ⟨d.view.logT⟩)
    (gathersOf : d.host.Outer → (Fin d.view.logRecords → F128) → (Fin 5 → F128) →
      List (RoutedGather oracles.bundle))
    (toPre : d.host.Outer → (Fin d.view.logRecords → F128) → (Fin 5 → F128) →
      VirtualOutput ⟨d.view.logT⟩ exit → d.link.Pre) :
    PrefixHandoff d where
  exit := exit
  lanesOf := lanesOf
  mixOf := mixOf
  routing := routingAt logT (placement.routing native)
  inputOf := inputOf
  gathersOf := gathersOf
  toPre := toPre
  sums := routingAt_sumsToClaim logT (Epoch1.Native.placedRouting_initial placement native)
  terminal :=
    routingAt_finalValueMatches logT (Epoch1.Native.placedRouting_terminal placement native)

end Schedule.SlotHandoff.PrefixHandoff

end BinaryJoltQed.Piop.Composition.Full
