import BinaryJoltQed.Piop.Binary.Proofs.FamilyTensors
import BinaryJoltQed.Piop.Binary.Proofs.PortExit.Memory
import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.PortBatchLaws

/-!
# The port exit closed by the cycle reduction and the opening

The port exit runs the memory read batch, then the port reduction. Its output test asks two
things: the memory read's output test and a true host output (`PortedHostTrue`). This file
closes the exit with the cycle reduction on `exitCycleInput` and the opening.

* The port reduction's last check rejects a residual. So the cover needs no residual premise:
  `portProtocol_undeferred` discharges it.
* The native value comes from the cycle reduction's address claim (`cyclesCoverExit_hosted`).
* The members' outputs come from the named facts of `FamilyTensors`.
* The memory read's output test stays a premise. For the pair read batch it is the batch's
  output language, `ReadOutputFromCycles`.

## Main results

* `ReadOutputFromCycles`: true cycle input claims give the pair read batch's output language.
* `portedHostTrue_finish`: the `finish` premise of the port exit for the output test
  `PortedHostTrue`.
* `checked_ported_through_opening`: the port exit, the cycle reduction and the opening.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Interaction Verifier.Transcript Hosted
open Router.Slots (Checked Errors bindPair)
open Memory.Bytecode.HostComposition (errors)
open Reduce.Cycles (TableView BatchShape ConfiguredInput AddedColumnClaim TensorClaim familySize
  sheetZero reduceCycles reduceCyclesRoundError familyDeferred)
open Openings (ColumnAccess configuredOpening openingRoundError)
open Memory.Bytecode (NativeConfiguration Occupancy Points addedDraws bytecodeShape bytecodeNative)
open Memory.Read (ReadConfig ReadBits PairReads PairReadOutput pairOutputLanguage)
open Reduce.Ports (HostedClaim claimShapes)
open Reduce.Ports.General
open BinaryJoltQed.Piop.Ports (PortId)

section ReadOutput

variable {O : OracleBundle} {X : Type} {admitted : Verifier.Admitted}
  {view : TableView admitted O} {sh : BatchShape admitted}

/-- **True cycle input claims give the pair read batch's output language.** This is the memory
clause of the cover for the scheduled host, whose read batch is the pair read batch. Its output
test is the batch's output language (`PortInventory.memoryHolds_checked`).

How to read it. `x.1` is the read batch's output inside the exit's output `x`. The clause asks
that, when the cycle input claims at `project x` hold, `x.1` is a true read output on `data`.

Why it is a named fact. The output language fixes every output claim of the read batch: the
register values, the RAM address and value claims and the pair values. The cycle reduction reads
only the RAM address claim and the register increment. The other claims are inputs of
`memory.value`, which runs between `memory.read` and `memory.bytecode` in Rust. The exit
composes the read batch directly with the port reduction, so no step of it checks them. The
missing definition is the exit with `memory.value` between the read batch and the port reduction.

`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:45` (`memory.read`)
and `:87` (`memory.value`) -/
def ReadOutputFromCycles {B : Type} (config : ReadConfig) (bitsOf : O.Data → ReadBits config)
    (plan : Memory.Read.PortPlan) (hooks : Memory.Read.PortHooks config O plan)
    (reads : PairReads config O) (project : PairReadOutput config plan × B → ConfiguredInput view sh)
    (data : O.Data) : Prop :=
  CyclesCoverExit project (fun x _ => (x.1, data) ∈ pairOutputLanguage config O bitsOf plan hooks
    reads) data

end ReadOutput

section Exit

variable {O : OracleBundle} {S A : Type} (contracts : PortId → PortFamilyContract O S)
  (ids : List PortId) (preceding : List (HostedClaim O))

/-- **`PortedHostTrue` meets the port exit's `finish` premise.** An undeferred output that passes
`PortedHostTrue` is a true host output at its draws. At each memory output `a`, this is the
premise `finish` of `PortInventory.portChecked_of_keccak_bigint` with `portPost := PortedHostTrue`.

How to read it. `portOutput` keeps the draws, so the members of the output's packet are the
members at `draws`. -/
theorem portedHostTrue_finish {shape : NativeShape} (native : A → NativePart O shape)
    (statement : A → S) :
    ∀ a draws result e, result.2.2.2.2.isNone = true →
      PortedHostTrue contracts ids (native a) preceding (statement a)
        (portOutput contracts ids draws preceding result, result) e →
      (result, e) ∈ hostOutputLanguage (native a)
        (membersAt contracts ids preceding (statement a) draws) :=
  fun _ _ _ _ _ host => host

/-- **The port exit, the cycle reduction and the opening are checked.** Take a certificate of the
port exit whose output test is the memory read's output test and `PortedHostTrue`. Run the cycle
reduction on `exitCycleInput` and then the opening. The three steps are checked with the output
test `True` and the error of the exit, then the reduction's, then the opening's.

How to read it. The exit is `bindPair s` with the port reduction. `exitCycleInput` builds the
cycle reduction's input from its output. The memory read's output `a` fixes the bytecode batch's
points `points a`, its coefficients `coefficients a`, the earlier claims `upstream a`, the added
column claims `added a` and the tensor claims `family a`.

Why each premise is there.
* `exit`: the port exit's certificate. For the two ported families,
  `PortInventory.holds_checked_of_continuation` gives it. Its second step is
  `PortInventory.portChecked_of_keccak_bigint` at each output `a`, with
  `portPost := PortedHostTrue`. That certificate's `finish` is `portedHostTrue_finish` at `a`.
* `keeps`: the read batch returns its data (`PortInventory.pairBatch_keeps`).
* `agree`: the opening reads the committed table.
* `rows`: the cycle reduction reads the bytecode batch's trace. It gives the native value.
* `noDeferral`: no member defers. With the port reduction's last check it gives the residual.
* `memory`: true cycle input claims give the memory read's output test. For the pair read batch
  this is `ReadOutputFromCycles`.
* `members`: true tensor claims give the members' outputs. `membersFromTensors_two_family` gives
  it from one named fact per family.

`crates/binary-jolt-verifier/src/verifier.rs::verify_body`,
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::from_upstream` -/
theorem checked_ported_through_opening {p : OracleProtocolSpec} [Choreo.HasUniformChallenges p]
    {s : Choreo .oracle (.base O) O Unit Unit A p} {data : O.Data} {state : Prop}
    {checkedOut : A → O.Data → Prop} {admitted : Verifier.Admitted}
    {err : Errors (Router.Slots.PairSpec p
      (portProtocolSpec contracts ids (bytecodeShape admitted) (claimShapes preceding)))}
    (trace : O.Data → BitTable admitted)
    (native : NativeConfiguration admitted) (occupancy : Occupancy) (points : A → Points admitted)
    (coefficients : A → Fin (17 + addedDraws native occupancy) → F128)
    (nativeTargets : A → Fin (bytecodeShape admitted).claimCount → F128) (statement : A → S)
    (exit : Checked (bindPair s fun a => portProtocol contracts ids
        (bytecodeNative (bundle := O) trace native occupancy (points a) (coefficients a))
        preceding (nativeTargets a) (statement a)) data state
      (fun out e => checkedOut out.1 data ∧ PortedHostTrue contracts ids
        (bytecodeNative (bundle := O) trace native occupancy (points out.1) (coefficients out.1))
        preceding (statement out.1) out.2 e) err)
    (keeps : ∀ tr, (s.eval data tr).2.2 = data)
    (view : TableView admitted O) (sh : BatchShape admitted) {access : ColumnAccess view}
    (agree : access.Agrees) (upstream : A → UpstreamCycleClaims)
    (added : A → Fin sh.addedCount → AddedColumnClaim view.traceColumns)
    (family : A → PortOutput contracts ids →
      HostOutput (bytecodeShape admitted) (claimShapes preceding ++ portShapes contracts ids) →
      Fin (familySize sh) → TensorClaim view)
    (rows : (fun j => sheetZero (view.traceRow data j)) = fieldTable (trace data))
    (noDeferral : deferredMember (claimShapes preceding ++ portShapes contracts ids) = none)
    (memory : CyclesCoverExit
      (exitCycleInput (shapes := claimShapes preceding ++ portShapes contracts ids) view sh native
        occupancy points coefficients upstream added family)
      (fun x _ => checkedOut x.1 data) data)
    (members : MembersFromTensors
      (exitCycleInput (shapes := claimShapes preceding ++ portShapes contracts ids) view sh native
        occupancy points coefficients upstream added family)
      (fun x => x.2.2) (fun x => membersAt contracts ids preceding (statement x.1) x.2.1.draws)
      data) :
    Checked ((bindPair s fun a => portProtocol contracts ids
        (bytecodeNative (bundle := O) trace native occupancy (points a) (coefficients a))
        preceding (nativeTargets a) (statement a)).bind fun out =>
          (reduceCycles view sh (exitCycleInput view sh native occupancy points coefficients
            upstream added family out)).bind (configuredOpening view sh access)) data state
      (fun _ _ => True)
      (errors err (errors (reduceCyclesRoundError view sh)
        (openingRoundError view (familyDeferred view sh)))) := by
  refine checked_through_opening_guarded (guard := fun x _ => x.2.2.2.2.2.2.isNone = true) exit
    (bindPair_keeps keeps fun a d tr => Composition.Full.Schedule.portProtocol_keeps contracts ids
      _ preceding (nativeTargets a) (statement a) d tr) ?_ agree _
    (cyclesCoverExit_hosted contracts ids preceding view sh trace native occupancy points
      coefficients upstream added family statement checkedOut data rows noDeferral memory members)
  exact bindPair_checks_give (guard := fun (_ : A) (b : PortOutput contracts ids ×
    HostOutput (bytecodeShape admitted) (claimShapes preceding ++ portShapes contracts ids)) =>
      b.2.2.2.2.2.isNone = true) data
    fun a d tr => portProtocol_undeferred contracts ids _ preceding (nativeTargets a) (statement a)
      d tr

end Exit

end BinaryJoltQed.Piop.Binary
