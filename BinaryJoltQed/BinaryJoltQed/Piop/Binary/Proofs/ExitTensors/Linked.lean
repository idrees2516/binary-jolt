import BinaryJoltQed.Piop.Binary.Proofs.ExitTensors.Fields
import BinaryJoltQed.Piop.Binary.Proofs.PortExit.Deferral

/-!
# The port exit returns linked outputs

The family facts `KeccakMembersFromTensors` and `BigintMembersFromTensors` hold on linked exit
outputs: outputs whose port packet the port reduction extracted from its host output
(`LinkedExitOutput`). This file shows that every run of the port reduction returns such an
output. It then states the exit theorem with the member fact asked only on linked outputs.

## What Rust does

The port batch reads each family's fields from the host's member outputs
(`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::with_port_members`).
So the packet the cycle reduction reads is always the one the host produced.

## Main statements

* `portProtocol_linked`: every run of the port reduction returns a linked output.
* `cyclesCoverExit_hosted_linked`: `cyclesCoverExit_hosted` with the member fact on linked
  outputs, under the guard that the output is linked.
* `checked_ported_through_opening_of_linked`: the port exit, the cycle reduction and the opening
  are checked, with the member fact on linked outputs only.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Interaction PFunctor Verifier.Transcript Hosted
open Router.Slots (Checked Errors bindPair)
open Memory.Bytecode.HostComposition (errors)
open Reduce.Cycles (TableView BatchShape AddedColumnClaim TensorClaim familySize sheetZero
  reduceCycles reduceCyclesRoundError familyDeferred)
open Openings (ColumnAccess configuredOpening openingRoundError)
open Memory.Bytecode (NativeConfiguration Occupancy Points addedDraws bytecodeShape bytecodeNative)
open Reduce.Ports (HostedClaim claimShapes)
open Reduce.Ports.General
open BinaryJoltQed.Piop.Ports (PortId)

variable {O : OracleBundle} {S A : Type} (contracts : PortId → PortFamilyContract O S)
  (ids : List PortId) (preceding : List (HostedClaim O))

/-- **Every run of the port reduction returns a linked output.** The packet of the output is the
one `portOutput` extracts from the host output, at the packet's own draws.

How to read it. `r.2.1` is the output pair of the run `r`: the packet `r.2.1.1` and the host
output `r.2.1.2`. The statement holds for every transcript, passing or not.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::with_port_members` -/
theorem portProtocol_linked {shape : NativeShape} (native : NativePart O shape)
    (nativeTargets : Fin shape.claimCount → F128) (statement : S) (d : O.Data)
    (tr : OracleTranscript (portProtocolSpec contracts ids shape (claimShapes preceding))) :
    ((portProtocol contracts ids native preceding nativeTargets statement).eval d tr).2.1.1 =
      portOutput contracts ids
        ((portProtocol contracts ids native preceding nativeTargets statement).eval d
          tr).2.1.1.draws preceding
        ((portProtocol contracts ids native preceding nativeTargets statement).eval d tr).2.1.2 := by
  let q := hostProtocolSpec shape (claimShapes preceding ++ portShapes contracts ids)
  obtain ⟨first, tail, rfl⟩ : ∃ (first : OracleTranscript (drawSpec contracts ids))
      (tail : OracleTranscript (FreeM.append q fun _ => OracleProtocolSpec.done)),
      tr = Generic.Transcript.append (drawSpec contracts ids)
        (fun _ => FreeM.append q fun _ => OracleProtocolSpec.done) first tail :=
    ⟨_, _, (Generic.Transcript.append_split (drawSpec contracts ids) _ tr).symm⟩
  obtain ⟨body, ⟨⟩, rfl⟩ : ∃ (body : OracleTranscript q)
      (last : OracleTranscript OracleProtocolSpec.done),
      tail = Generic.Transcript.append q (fun _ => OracleProtocolSpec.done) body last :=
    ⟨_, _, (Generic.Transcript.append_split q _ tail).symm⟩
  unfold portProtocol
  erw [Choreo.eval_bind]
  generalize (drawProtocol contracts ids ()).eval d first = run
  obtain ⟨checks, draws, mid⟩ := run
  dsimp only
  erw [Choreo.eval_bind]
  generalize (hostProtocol native _ _).eval mid body = run
  obtain ⟨later, result, out⟩ := run
  rfl

section Exit

variable {admitted : Verifier.Admitted}

/-- **True cycle input claims cover the port exit's output test, on linked outputs.** This is
`cyclesCoverExit_hosted` with the member fact asked only on linked outputs. The output test
gains the guard that the output is linked.

How to read it. The output `x` is the earlier output `x.1`, the port packet `x.2.1` and the host
output `x.2.2`. The first guard says the packet is the one extracted from the host output. The
second is the port reduction's final check.

Why each premise is there. They are those of `cyclesCoverExit_hosted`. `members` ranges over
`LinkedExitOutput`, since the family facts are proved there.

`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::from_upstream` -/
theorem cyclesCoverExit_hosted_linked (view : TableView admitted O) (sh : BatchShape admitted)
    (trace : O.Data → BitTable admitted) (native : NativeConfiguration admitted)
    (occupancy : Occupancy) (points : A → Points admitted)
    (coefficients : A → Fin (17 + addedDraws native occupancy) → F128)
    (upstream : A → UpstreamCycleClaims)
    (added : A → Fin sh.addedCount → AddedColumnClaim view.traceColumns)
    (family : A → PortOutput contracts ids →
      HostOutput (bytecodeShape admitted) (claimShapes preceding ++ portShapes contracts ids) →
      Fin (familySize sh) → TensorClaim view)
    (statement : A → S) (checkedOut : A → O.Data → Prop) (data : O.Data)
    (rows : (fun j => sheetZero (view.traceRow data j)) = fieldTable (trace data))
    (noDeferral : deferredMember (claimShapes preceding ++ portShapes contracts ids) = none)
    (memory : CyclesCoverExit
      (exitCycleInput (shapes := claimShapes preceding ++ portShapes contracts ids) view sh native
        occupancy points coefficients upstream added family)
      (fun x _ => checkedOut x.1 data) data)
    (members : MembersFromTensors
      (fun x : LinkedExitOutput contracts ids A (bytecodeShape admitted) preceding =>
        exitCycleInput view sh native occupancy points coefficients upstream added family x.val)
      (fun x => x.val.2.2)
      (fun x => membersAt contracts ids preceding (statement x.val.1) x.val.2.1.draws) data) :
    CyclesCoverExit
      (exitCycleInput (shapes := claimShapes preceding ++ portShapes contracts ids) view sh native
        occupancy points coefficients upstream added family)
      (fun x e => x.2.1 = portOutput contracts ids x.2.1.draws preceding x.2.2 →
        x.2.2.2.2.2.2.isNone = true → checkedOut x.1 data ∧
        PortedHostTrue contracts ids
          (bytecodeNative trace native occupancy (points x.1) (coefficients x.1)) preceding
          (statement x.1) x.2 e) data := by
  intro x holds linked undeferred
  refine ⟨memory x holds, ?_, members ⟨x, linked⟩ holds.2.2.2.2.2.1, ?_⟩
  · exact nativeValues_of_cycleClaims view sh trace native occupancy points coefficients upstream
      added family data rows x holds
  · exact residual_of_undeferred _ data x.2.2 noDeferral undeferred

/-- **The port exit, the cycle reduction and the opening are checked, with the member fact on
linked outputs.** This is `checked_ported_through_opening_of_passing` with `members` asked only
on `LinkedExitOutput`.

How to read it. A passing run of the port reduction has no residual and no deferring shape
(`portProtocol_undeferred`, `portProtocol_passing_undeferred`). Every run returns a linked
output (`portProtocol_linked`). So the cycle reduction need only cover linked outputs.

Why each premise is there. They are those of `checked_ported_through_opening_of_passing`, with
`members` on linked outputs.

`crates/binary-jolt-verifier/src/verifier.rs::verify_body`,
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::from_upstream` -/
theorem checked_ported_through_opening_of_linked {p : OracleProtocolSpec}
    [Choreo.HasUniformChallenges p]
    {s : Choreo .oracle (.base O) O Unit Unit A p} {data : O.Data} {state : Prop}
    {checkedOut : A → O.Data → Prop}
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
    (memory : CyclesCoverExit
      (exitCycleInput (shapes := claimShapes preceding ++ portShapes contracts ids) view sh native
        occupancy points coefficients upstream added family)
      (fun x _ => checkedOut x.1 data) data)
    (members : MembersFromTensors
      (fun x : LinkedExitOutput contracts ids A (bytecodeShape admitted) preceding =>
        exitCycleInput view sh native occupancy points coefficients upstream added family x.val)
      (fun x => x.val.2.2)
      (fun x => membersAt contracts ids preceding (statement x.val.1) x.val.2.1.draws) data) :
    Checked ((bindPair s fun a => portProtocol contracts ids
        (bytecodeNative (bundle := O) trace native occupancy (points a) (coefficients a))
        preceding (nativeTargets a) (statement a)).bind fun out =>
          (reduceCycles view sh (exitCycleInput view sh native occupancy points coefficients
            upstream added family out)).bind (configuredOpening view sh access)) data state
      (fun _ _ => True)
      (errors err (errors (reduceCyclesRoundError view sh)
        (openingRoundError view (familyDeferred view sh)))) := by
  refine checked_through_opening_guarded (guard := fun x _ =>
      (x.2.2.2.2.2.2.isNone = true ∧
        deferredMember (claimShapes preceding ++ portShapes contracts ids) = none) ∧
      x.2.1 = portOutput contracts ids x.2.1.draws preceding x.2.2) exit
    (bindPair_keeps keeps fun a d tr => Composition.Full.Schedule.portProtocol_keeps contracts ids
      _ preceding (nativeTargets a) (statement a) d tr) ?_ agree _ ?_
  · exact bindPair_checks_give (guard := fun (_ : A) (b : PortOutput contracts ids ×
      HostOutput (bytecodeShape admitted) (claimShapes preceding ++ portShapes contracts ids)) =>
        (b.2.2.2.2.2.isNone = true ∧
          deferredMember (claimShapes preceding ++ portShapes contracts ids) = none) ∧
        b.1 = portOutput contracts ids b.1.draws preceding b.2) data
      fun a d tr passed =>
        ⟨⟨portProtocol_undeferred contracts ids _ preceding (nativeTargets a) (statement a) d tr
          passed,
        portProtocol_passing_undeferred contracts ids _ preceding (nativeTargets a) (statement a)
          d tr passed⟩,
        portProtocol_linked contracts ids preceding _ (nativeTargets a) (statement a) d tr⟩
  · intro x holds guard
    exact cyclesCoverExit_hosted_linked contracts ids preceding view sh trace native occupancy
      points coefficients upstream added family statement checkedOut data rows guard.1.2 memory
      members x holds guard.2 guard.1.1

end Exit

end BinaryJoltQed.Piop.Binary
