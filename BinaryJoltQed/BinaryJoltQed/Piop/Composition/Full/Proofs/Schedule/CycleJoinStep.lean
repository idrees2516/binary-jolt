import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.CycleJoinStage
import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.StepCertificate

/-!
# The binary component's router steps as one schedule step

The binary component's router steps are three: the step before the join (the slot batch and the
port prefix), the configured cycle join, and the step after it (`memory.value`). The component
names them `BinaryHost.join`, tied to the join by `BinaryHost.CycleJoin`. This file makes them one
schedule step and certifies that step at rows that price all three.

This single step is not a stage of Rust's run. Rust runs the three parts at `router.slots`,
`router.cycles` and `memory.value`, with other stages between the join and `memory.value`
(`JoinRows.lean`). The scheduled host runs them as three schedule steps
(`Schedule.HostBatches.withJoinSteps`). The certificate here is a fact about the binary segment.

The step's port exit reads the run's port tables over the full verifier's committed data,
`committedInventory`. So the port exit claims that the step certifies are `PortExitHolds`
(`portedExit_holds_iff`).

A cycle join stage's step is this step (`CycleJoinStage.toStep_eq`).

## Main definitions

* `cycleJoinStep`: the router steps around the cycle join, as a schedule step.
* `JoinStart`: the step's start condition, the residual equation and the outer facts.

## Main results

* `Step.checkedAt_ofScript`: a script that keeps the data, certified at rows that price it
  exactly, is a certified step.
* `CycleJoinStage.toStep_eq`: a cycle join stage's step is the cycle-join step.
* `cycleJoinStep_checkedAt`: the cycle-join step is certified at its rows. If the residual
  equation or the outer facts fail, the rest sees a false join output or a false port exit.
* `CycleJoinStage.toStep_checkedAt`: the same for the step of a cycle join stage.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor
open Router.Slots (Checked Errors)
open Spec.Full.Epoch1 (Shape)
open BinaryJoltQed.Piop.Binary (PortedClaims BinaryView BinaryHost CycleStage DigitPointer)
open BinaryJoltQed.Piop.Keccak.Link (LocalLogsOf)
open Ledger.Full (KeccakShape)
open Verifier.Transcript (F128)
open scoped ENNReal

namespace Schedule

variable {I : Type} {B : OracleBundle} {σ Y : Type}

/-- **A script that keeps the data gives a certified step.** Take a script whose rows `rows`
price it exactly and which returns the committed data it starts from. Suppose that at each
incoming value `x` the script is sound from `pre x` to `mid x` at the errors of `rows`. Then the
step `Step.ofScript` is certified at `rows` from `pre` to `post`.

Why each premise is there:
* `exact`: the rest's challenges start right after the script's rows (`ledgerError_append`).
* `keeps`: the rest is then needed only at the same data.
* `mid_of_post`: the rest's start condition `post` on the merged value implies the script's end
  condition `mid`. So a false `mid` gives a false `post`, which the rest catches.
`crates/binary-jolt-verifier/src/grinding/phase.rs::PhaseSite` -/
theorem Step.checkedAt_ofScript (p : OracleProtocolSpec) [Choreo.HasUniformChallenges p]
    (script : I → σ → Choreo .oracle (.base B) B Unit Unit Y p) (merge : σ → Y → σ)
    (rows : List Ledger.Full.Event) (i : I) (d : B.Data) {pre post : σ → Prop}
    {mid : σ → Y → B.Data → Prop} (exact : ExactlyPricedBy rows p)
    (keeps : ∀ x tr, ((script i x).eval d tr).2.2 = d)
    (cert : ∀ x, Checked (script i x) d (pre x) (mid x) (ledgerError rows p))
    (mid_of_post : ∀ x y, post (merge x y) → mid x y d) :
    (Step.ofScript p script merge).CheckedAt rows i d pre post := by
  intro q hq rest k fin x hk
  have h := Router.Slots.Checked.bind_of_keeps (cert x) (keeps x)
    (k := fun y => k (merge x y))
    fun y => (hk (merge x y)).weaken (mid_of_post x y) fun _ _ h => h
  rw [ledgerError_append (fun _ => q) exact] at h
  exact h

end Schedule

open Schedule (Step)

section Join

variable {s : Shape} (admitted : s.IndexCompatible) {keccak : KeccakShape}
  (hlogs : LocalLogsOf keccak s.records) (mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors)
  (config : BinaryJoltQed.Piop.Memory.Read.ReadConfig) (sameT : config.logT = s.logT)
variable {view : BinaryView (committedBundle s)} {drawCount : ℕ}
  {outerSpec preSpec afterSpec bytecodeSpec : OracleProtocolSpec}
  [Choreo.HasUniformChallenges preSpec] [Choreo.HasUniformChallenges afterSpec]
  {stage : CycleStage (committedBundle s)}
  {host : BinaryHost view drawCount outerSpec (stage.joinSpec preSpec afterSpec) bytecodeSpec}
  {I σ : Type}

/-- **The router steps around the cycle join, as a schedule step.** At the instance `i` and the
value `v` of the earlier stages, the step runs the host's router steps `host.join` on the outer
result `yOf i v`, the gather coefficients `sigmaOf i v` and the draws `lambdasOf i v`. It merges
the router steps' output into the value with `merge`.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::cycle_batch` -/
def cycleJoinStep (yOf : I → σ → host.Outer) (sigmaOf : I → σ → Fin view.logRecords → F128)
    (lambdasOf : I → σ → Fin 5 → F128) (merge : σ → host.Joined → σ) :
    Step I (committedBundle s) σ :=
  Step.ofScript (stage.joinSpec preSpec afterSpec)
    (fun i v => host.join (yOf i v) (sigmaOf i v) (lambdasOf i v)) merge

variable (host) in
/-- **The start condition of the router steps.** Two facts at the outer result `y`, the gather
coefficients `sigma` and the draws `lambdas`, on the committed data `d`.

* If the digits encode the view's pointers, with cycle zero at every dead record, then the
  prior term plus the gather residual is zero.
* The outer facts `outerOk y` hold.

This is the start state of `BinaryHost.CycleJoin.checked_outputs`. -/
def JoinStart (digits : DigitPointer (committedBundle s) view.logT)
    (d : (committedBundle s).Data) (outerOk : host.Outer → Prop) (y : host.Outer)
    (sigma : Fin view.logRecords → F128) (lambdas : Fin 5 → F128) : Prop :=
  (digits.Encodes d view.logRecords (view.pointer d) ∧
      (∀ record, view.live ≤ record → view.pointer d record = 0) →
      host.prior y sigma d +
        view.gatherResidual (host.endpoint y) sigma (host.values y) lambdas d = 0) ∧
    outerOk y

/-- **The cycle-join step is certified at its rows.** Suppose the step before the join is sound
for the ported exit over the run's tables (`hPre`). Then the step is certified from
`JoinStart` to two claims on the value it passes on: the join's output claims are true, and
the port exit claims `PortExitHolds` hold for the reported claims.

Why each premise is there:
* `agree`, `contract`, `linkSound`: the configured join's own soundness.
* `exact`: the rows price the router steps exactly, so the rest's draws follow them.
* `errors`: the rows give the router steps' errors `CycleStage.joinErrors`.
* `joined_merge`: the value passed on records the router steps' output, read by `joined`.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::cycle_batch`,
`crates/binary-jolt-verifier/src/verifier/lanes.rs::PrefixContinuation::traced`, `:129`
(`PortExit::trace`) -/
theorem cycleJoinStep_checkedAt (link : host.CycleJoin stage)
    (sent : link.Pre → PortedClaims
      (committedInventory admitted hlogs mirrors config sameT).providerCount)
    (reported : host.Joined → PortedClaims
      (committedInventory admitted hlogs mirrors config sameT).providerCount)
    (reported_after : ∀ u out (data : (committedBundle s).Data) tr,
      reported ((link.after u out).eval data tr).2.1 = sent u)
    (linkError : ℝ≥0∞) (agree : stage.batch.TerminalAgrees)
    (contract : stage.native.OutputContract)
    (linkSound : Router.Cycles.LinkPhaseSound linkError stage.phase stage.native stage.hosted)
    (digits : DigitPointer (committedBundle s) view.logT) (d : (committedBundle s).Data)
    {outerOk : host.Outer → Prop} (preErr : Errors preSpec) (afterErr : Errors afterSpec)
    (hPre : link.PreSound
      (link.portedExit (committedInventory admitted hlogs mirrors config sameT)
        sent reported reported_after) digits d outerOk preErr)
    (rows : List Ledger.Full.Event)
    (exact : ExactlyPricedBy rows (stage.joinSpec preSpec afterSpec))
    (errors : stage.joinErrors linkError preErr afterErr =
      ledgerError rows (stage.joinSpec preSpec afterSpec))
    (yOf : I → σ → host.Outer) (sigmaOf : I → σ → Fin view.logRecords → F128)
    (lambdasOf : I → σ → Fin 5 → F128) (merge : σ → host.Joined → σ)
    (joined : σ → host.Joined) (joined_merge : ∀ v z, joined (merge v z) = z) (i : I) :
    (cycleJoinStep yOf sigmaOf lambdasOf merge).CheckedAt rows i d
      (fun v => JoinStart host digits d outerOk (yOf i v) (sigmaOf i v) (lambdasOf i v))
      (fun v => stage.OutputHolds (link.cycleOutput (joined v)) d ∧
        PortExitHolds admitted hlogs mirrors config sameT
          (reported (joined v)) d) := by
  refine Schedule.Step.checkedAt_ofScript _ _ merge rows i d exact
    (mid := fun _ z out => stage.OutputHolds (link.cycleOutput z) out ∧
      PortExitHolds admitted hlogs mirrors config sameT (reported z) d)
    (fun v => host.join_keeps (yOf i v) (sigmaOf i v) (lambdasOf i v) d) (fun v => ?_)
    fun v z h => by rwa [joined_merge] at h
  rw [← errors]
  exact (link.checked_outputs _ linkError agree contract linkSound digits d preErr afterErr hPre
    (yOf i v) (sigmaOf i v) (lambdasOf i v)).weaken id fun z out h =>
      ⟨h.1, (portedExit_holds_iff admitted hlogs mirrors config sameT link sent
        reported reported_after (reported z) d).2 h.2⟩

/-- **A cycle join stage's step is the cycle-join step.** It runs the stage's router steps at
the stage's outer output and gather draw, and merges their output with the stage's `merge`.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` -/
theorem Schedule.CycleJoinStage.toStep_eq (d : Schedule.CycleJoinStage I (committedBundle s) σ) :
    d.toStep = cycleJoinStep d.outerOf d.sigmaOf d.lambdasOf d.merge :=
  rfl

/-- **The step of a cycle join stage is certified at its rows.** This is
`cycleJoinStep_checkedAt` for the stage's link, outer output, gather draw and merge. The port
exit in `hPre` is that of `d.withPortedExit` over the run's tables.

The premises are those of `cycleJoinStep_checkedAt`, read at the stage `d`.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::cycle_batch`,
`crates/binary-jolt-verifier/src/verifier/lanes.rs::PrefixContinuation::traced`, `:129`
(`PortExit::trace`) -/
theorem Schedule.CycleJoinStage.toStep_checkedAt
    (d : Schedule.CycleJoinStage I (committedBundle s) σ)
    (sent : d.link.Pre → PortedClaims
      (committedInventory admitted hlogs mirrors config sameT).providerCount)
    (reported : d.host.Joined → PortedClaims
      (committedInventory admitted hlogs mirrors config sameT).providerCount)
    (reported_after : ∀ u out (data : (committedBundle s).Data) tr,
      reported ((d.link.after u out).eval data tr).2.1 = sent u)
    (linkError : ℝ≥0∞) (agree : d.stage.batch.TerminalAgrees)
    (contract : d.stage.native.OutputContract)
    (linkSound : Router.Cycles.LinkPhaseSound linkError d.stage.phase d.stage.native
      d.stage.hosted)
    (digits : DigitPointer (committedBundle s) d.view.logT) (data : (committedBundle s).Data)
    {outerOk : d.host.Outer → Prop} (preErr : Errors d.preSpec) (afterErr : Errors d.afterSpec)
    (hPre : d.link.PreSound
      (d.link.portedExit (committedInventory admitted hlogs mirrors config sameT)
        sent reported reported_after) digits data outerOk preErr)
    (rows : List Ledger.Full.Event)
    (exact : ExactlyPricedBy rows (d.stage.joinSpec d.preSpec d.afterSpec))
    (errors : d.stage.joinErrors linkError preErr afterErr =
      ledgerError rows (d.stage.joinSpec d.preSpec d.afterSpec))
    (joined : σ → d.host.Joined) (joined_merge : ∀ v z, joined (d.merge v z) = z) (i : I) :
    d.toStep.CheckedAt rows i data
      (fun v => JoinStart d.host digits data outerOk (d.outerOf i v) (d.sigmaOf i v)
        (d.lambdasOf i v))
      (fun v => d.stage.OutputHolds (d.link.cycleOutput (joined v)) data ∧
        PortExitHolds admitted hlogs mirrors config sameT (reported (joined v)) data) :=
  cycleJoinStep_checkedAt admitted hlogs mirrors config sameT d.link sent reported reported_after
    linkError agree contract linkSound digits data preErr afterErr hPre rows exact
    errors d.outerOf d.sigmaOf d.lambdasOf d.merge joined joined_merge i

end Join

end BinaryJoltQed.Piop.Composition.Full
