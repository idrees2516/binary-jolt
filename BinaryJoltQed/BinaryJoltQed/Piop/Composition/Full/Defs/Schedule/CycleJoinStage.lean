import BinaryJoltQed.Piop.Binary.Proofs.PortedExit
import BinaryJoltQed.Piop.Composition.Full.Defs.PortExit
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Compose

/-!
# The binary component's router steps as the schedule's cycle join

The binary segment runs its router steps as `BinaryHost.join`. A cycle join `link` says that
these steps are a step before the join, the configured cycle join, and a step after it. Rust runs
the three parts at `router.slots`, `router.cycles` and `memory.value`. The port exit names the
claims sent after the gather residual, which later stages check.

This file records the router steps with their port exit. `HostBatches.withJoinSteps`
(`Proofs/Schedule/JoinSteps.lean`) places the three parts in the schedule at those three stages.
For a run over the full verifier's committed data, the port exit is the ported exit over the
run's inventory (`CycleJoinStage.withPortedExit`). Its claims hold exactly when `PortExitHolds`
does.

## Main definitions

* `CycleJoinStage`: the binary host's router steps, placed in the schedule, with a port exit.
* `CycleJoinStage.toStep`: those steps as a step of the schedule.
* `CycleJoinStage.withPortedExit`: the same stage with the ported exit of an inventory.

## Main results

* `CycleJoinStage.toStep_eq_join`: the step runs the step before the join, the configured
  cycle join and the step after it.
* `CycleJoinStage.committedExit_holds_iff`: over the run's inventory, the exit's claims hold
  exactly when `PortExitHolds` does.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Schedule

open Interactive Verifier.Transcript
open BinaryJoltQed.Piop.Binary (BinaryView BinaryHost CycleStage PortInventory PortedClaims)

/-- **The binary host's router steps, placed in the schedule.** The verifier serves instances
of type `I`, reads the committed oracles `B` and passes values of type `σ` between stages.

* `view` through `host` fix the binary segment. `link` says its router steps are the step
  `pre`, the configured cycle join of `stage`, and the step `after`.
* `preUniform` and `afterUniform` say that the steps around the join draw every challenge
  uniformly. With the join's own draws, the router steps then draw uniformly. The schedule needs
  it, and the join's soundness reads the draws in this form.
* `outerOf`, `sigmaOf` and `lambdasOf` read, from the instance and the earlier stages' value,
  the outer output and the gather draw $(\sigma, \lambda)$ that the router steps start from.
* `merge v z` is the value passed on after the router steps output `z`.
* `exit` is the port exit: the claims sent after the gather residual, checked later.

`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles`,
`crates/binary-jolt-verifier/src/verifier/lanes.rs::PrefixContinuation::traced`, `:129`
(the port exit's `trace` call) -/
structure CycleJoinStage (I : Type) (B : OracleBundle) (σ : Type) : Type 1 where
  /-- The binary view of the committed oracles. -/
  view : BinaryView B
  /-- The number of record draws of the binary segment. -/
  drawCount : ℕ
  /-- The wire of the binary segment's outer batch. -/
  outerSpec : OracleProtocolSpec
  /-- The wire of the step before the join. -/
  preSpec : OracleProtocolSpec
  /-- The wire of the step after the join. -/
  afterSpec : OracleProtocolSpec
  /-- The wire of the binary segment's bytecode batch. -/
  bytecodeSpec : OracleProtocolSpec
  /-- The configured cycle join. -/
  stage : CycleStage B
  /-- The binary segment. -/
  host : BinaryHost view drawCount outerSpec (stage.joinSpec preSpec afterSpec) bytecodeSpec
  /-- The router steps are the step before the join, the join and the step after it. -/
  link : host.CycleJoin stage
  /-- The step before the join draws every challenge uniformly. -/
  [preUniform : Choreo.HasUniformChallenges preSpec]
  /-- The step after the join draws every challenge uniformly. -/
  [afterUniform : Choreo.HasUniformChallenges afterSpec]
  /-- The outer output that the router steps start from. -/
  outerOf : I → σ → host.Outer
  /-- The gather draw $\sigma$. -/
  sigmaOf : I → σ → Fin view.logRecords → F128
  /-- The gather draw $\lambda$. -/
  lambdasOf : I → σ → Fin 5 → F128
  /-- The value passed on after the router steps. -/
  merge : σ → host.Joined → σ
  /-- The port exit of the step before the join. -/
  exit : link.PortExit

variable {I : Type} {B : OracleBundle} {σ : Type}

attribute [instance] CycleJoinStage.preUniform CycleJoinStage.afterUniform

namespace CycleJoinStage

/-- **The router steps as a step of the schedule.** At the instance `i` and the earlier value
`v` the step runs `BinaryHost.join` at the outer output and gather draw read from `v`. It
merges the output with `merge`.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` -/
def toStep (d : CycleJoinStage I B σ) : Step I B σ :=
  Step.ofScript (d.stage.joinSpec d.preSpec d.afterSpec)
    (fun i v => d.host.join (d.outerOf i v) (d.sigmaOf i v) (d.lambdasOf i v)) d.merge

/-- **The step runs the configured cycle join between its two neighbours.** At the instance `i`
and the value `v` it runs the step before the join, the join at the statement that step gives,
and the step after it (`BinaryHost.CycleJoin.join_eq`). -/
theorem toStep_eq_join (d : CycleJoinStage I B σ) :
    d.toStep = Step.ofScript (d.stage.joinSpec d.preSpec d.afterSpec)
      (fun i v => (d.link.pre (d.outerOf i v) (d.sigmaOf i v) (d.lambdasOf i v)).bind fun u =>
        (d.stage.join (d.link.statement u)).bind fun out => d.link.after u out) d.merge := by
  simp only [toStep, d.link.join_eq]

/-- **The same stage with the ported exit of the inventory `inventory`.** Its claims are the
memory claim and one increment claim per provider of the inventory.

How to read it: `sent` reads the claims off the step before the join, `reported` off the router
steps' output. `reported_after` says the step after the join reports what was sent before it.
`crates/binary-jolt-verifier/src/bitz/bridge/ports/prefix.rs::PortExit::trace` -/
def withPortedExit (d : CycleJoinStage I B σ) (inventory : PortInventory B)
    (sent : d.link.Pre → PortedClaims inventory.providerCount)
    (reported : d.host.Joined → PortedClaims inventory.providerCount)
    (reported_after : ∀ u out (data : B.Data) tr,
      reported ((d.link.after u out).eval data tr).2.1 = sent u) :
    CycleJoinStage I B σ :=
  { d with exit := d.link.portedExit inventory sent reported reported_after }

/-- **Changing the exit keeps the step.** The port exit names claims for later stages. It adds
no move to the router steps. -/
theorem withPortedExit_toStep (d : CycleJoinStage I B σ) (inventory : PortInventory B)
    (sent : d.link.Pre → PortedClaims inventory.providerCount)
    (reported : d.host.Joined → PortedClaims inventory.providerCount)
    (reported_after : ∀ u out (data : B.Data) tr,
      reported ((d.link.after u out).eval data tr).2.1 = sent u) :
    (d.withPortedExit inventory sent reported reported_after).toStep = d.toStep :=
  rfl

end CycleJoinStage

section Committed

open Spec.Full.Epoch1 (Shape)

variable {s : Shape} (admitted : s.IndexCompatible)
  {keccak : BinaryJoltQed.Piop.Ledger.Full.KeccakShape}
  (hlogs : BinaryJoltQed.Piop.Keccak.Link.LocalLogsOf keccak s.records)
  (mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors)
  (config : BinaryJoltQed.Piop.Memory.Read.ReadConfig) (sameT : config.logT = s.logT)

/-- **Over the run's inventory, the exit's claims hold exactly when `PortExitHolds` does.** The
stage is `d` with the ported exit over `committedInventory`, the port tables of the run.

So a schedule that places this stage's three steps with `HostBatches.withJoinSteps` leaves
`PortExitHolds` as the claims that `memory.read` and `reduce.ports` check later. -/
theorem CycleJoinStage.committedExit_holds_iff (d : CycleJoinStage I (committedBundle s) σ)
    (sent : d.link.Pre → PortedClaims
      (committedInventory admitted hlogs mirrors config sameT).providerCount)
    (reported : d.host.Joined → PortedClaims
      (committedInventory admitted hlogs mirrors config sameT).providerCount)
    (reported_after : ∀ u out (data : (committedBundle s).Data) tr,
      reported ((d.link.after u out).eval data tr).2.1 = sent u)
    (claims : PortedClaims
      (committedInventory admitted hlogs mirrors config sameT).providerCount)
    (data : (committedBundle s).Data) :
    (d.withPortedExit (committedInventory admitted hlogs mirrors config sameT)
        sent reported reported_after).exit.Holds claims data ↔
      PortExitHolds admitted hlogs mirrors config sameT claims data :=
  portedExit_holds_iff admitted hlogs mirrors config sameT d.link sent reported
    reported_after claims data

end Committed

end BinaryJoltQed.Piop.Composition.Full.Schedule
