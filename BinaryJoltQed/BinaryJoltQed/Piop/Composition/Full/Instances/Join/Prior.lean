import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.CycleJoinStage

/-!
# The binary host whose prior term is the other registered gathers' residual

The binary host's prior term (`BinaryHost.prior`) is the share of the other providers in the
join's input residual. Rust registers every gather of `router.slots` in one list
(`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`): M's
coverage gathers, then each binary product's gathers, then Xbigint's prefix claims, Keccak's RAM
gathers and each crossing's trace and RAM gathers. So the other gathers come in two runs, those
before the binary product's gathers and those after them, and the prior term is the sum of
their residuals.

This file sets the prior term of a host, a cycle join and a cycle join stage to that sum. Every
other field stays, so the router steps, their wires and the port exit are unchanged.

## Main definitions

* `registeredPriorHost`: the host with the prior term of the other registered gathers.
* `registeredPriorJoin`, `registeredPriorExit`: the same cycle join and port exit over it.
* `Schedule.CycleJoinStage.withRegisteredPrior`: the cycle join stage over it.

## Main results

* `registeredPriorHost_prior`: the prior term is the residual sum of the other gathers.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Verifier.Transcript
open BinaryJoltQed.Piop.Binary (BinaryView BinaryHost CycleStage)
open Router.Slots.Virtual (RoutedGather)

variable {O : OracleBundle} {view : BinaryView O} {drawCount : ℕ}
  {outerSpec joinSpec bytecodeSpec : OracleProtocolSpec}

/-- **The binary host whose prior term is the other registered gathers' residual.** At the outer
output `y` and the membership point $\sigma$, `before y σ` are the gathers that Rust registers
before the binary product's and `after y σ` those it registers after them. The prior term is the
sum of their residuals; every other field is the host's.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` (the
gather list) -/
def registeredPriorHost (host : BinaryHost view drawCount outerSpec joinSpec bytecodeSpec)
    (before after : host.Outer → (Fin view.logRecords → F128) → List (RoutedGather O)) :
    BinaryHost view drawCount outerSpec joinSpec bytecodeSpec :=
  { host with
    prior := fun y sigma data =>
      ((before y sigma ++ after y sigma).map fun g => g.residual view.logT data).sum }

/-- The prior term of `registeredPriorHost` is the residual sum of the other gathers. -/
theorem registeredPriorHost_prior (host : BinaryHost view drawCount outerSpec joinSpec bytecodeSpec)
    (before after : host.Outer → (Fin view.logRecords → F128) → List (RoutedGather O))
    (y : host.Outer) (sigma : Fin view.logRecords → F128) (data : O.Data) :
    (registeredPriorHost host before after).prior y sigma data =
      ((before y sigma ++ after y sigma).map fun g => g.residual view.logT data).sum :=
  rfl

section Join

variable {stage : CycleStage O} {preSpec afterSpec : OracleProtocolSpec}
  {host : BinaryHost view drawCount outerSpec (stage.joinSpec preSpec afterSpec) bytecodeSpec}
  (before after : host.Outer → (Fin view.logRecords → F128) → List (RoutedGather O))

/-- **The cycle join over the host with the registered prior term.** The prior term is not part
of the router steps, so the steps are the join's own. -/
def registeredPriorJoin (link : host.CycleJoin stage) :
    (registeredPriorHost host before after).CycleJoin stage :=
  { link with }

/-- **The port exit over the host with the registered prior term.** Its claims are the exit's
own. -/
def registeredPriorExit {link : host.CycleJoin stage} (ports : link.PortExit) :
    (registeredPriorJoin before after link).PortExit :=
  { ports with }

end Join

/-- **The cycle join stage whose host has the registered prior term.** Only the binary host's
prior term changes (`registeredPriorHost`); the router steps, the values read from the
schedule and the port exit are those of `d`. -/
def Schedule.CycleJoinStage.withRegisteredPrior {I : Type} {B : OracleBundle} {σ : Type}
    (d : Schedule.CycleJoinStage I B σ)
    (before after : d.host.Outer → (Fin d.view.logRecords → F128) → List (RoutedGather B)) :
    Schedule.CycleJoinStage I B σ :=
  { d with
    host := registeredPriorHost d.host before after
    link := registeredPriorJoin before after d.link
    exit := registeredPriorExit before after d.exit }

end BinaryJoltQed.Piop.Composition.Full
