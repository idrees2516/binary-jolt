import BinaryJoltQed.Piop.Binary.Proofs.PortExit.Opened

/-!
# Deferral in the port exit, as Rust has it

Rust uses the word "deferred" for two different things near the port reduction. Only one of
them is a hosted residual. This file records both, and what the Lean port reduction does.

## A hosted member that defers its final claim

A hosted member defers its final claim when its terminal returns `None` in place of a term.
The engine's terminal step then leaves that member out and computes the residual $s - e$.
Without a deferring member it checks $s = e$ and computes no residual. Rust stores the residual
in the deferring member's endpoint (`Endpoint::residual`); the Lean host returns it as a separate
output claim.
* `crates/binary-jolt-verifier/src/stages/engine.rs::Hosted`.
* `crates/binary-jolt-verifier/src/stages/engine.rs::verify`: at most one member defers (line
  764 rejects a second), and lines 781 to 786 set the residual or check the claim.

Only the cycle reduction's family members return `None`, when the member grows, and the residual
is then closed in `open.columns`
(`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::FamilyHost`,
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs::FamilyMember::defer`).
The terminal of the port members `stages/reduce/ports/batch/carrier.rs::FamilyCheck` always
returns a term. So no port family defers in this sense. The Bytecode host that runs the port
members has no deferring member either. It runs on the batch engine, whose terminal check adds
every hosted member's term (`stages/engine.rs::verify`), and it carries each port family's checks
through `carrier.rs::Held`, whose terminal is the check's expected final claim. Its other members
are the early link, integer, product and Xbigint members (`verifier/memory/stream.rs::verify`).
None of their types defers.

## A deferred port endpoint

A port endpoint field may hold a `DeferredEnd` (the field `deferred` of
`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::EndpointField`). It is not a
residual. It holds the field's segment reads unevaluated, next to the sent values plus their
constants (`endpoint.rs::endpoint_values_for_verifier`).
* When it is set. `stages/reduce/ports/batch/carrier.rs::with_port_members` takes a flag
  `keep_functionals`. When the flag is false, `FamilyEnd` builds every family's end as deferred
  (`carrier.rs:141` and `carrier.rs:160`), and `carrier.rs:497` returns one deferred field.
  Both `prepare_ports` (`stages/reduce/ports/batch/pipeline.rs::prepare_ports`, flag at line 172)
  and the verifier's `prepare_ports_stream` (`pipeline.rs::prepare_ports_stream`, flag at line 229)
  pass `false`. So in the verifier every family's end is deferred, for every family and every shape.
* What `pipeline.rs::PortBatchInputs::new` does with it. Nothing: it builds the fields,
  points and bounds before the members run.
* Where it goes. `PortClaims::new_fused`
  (`stages/reduce/ports/batch/claims.rs::PortClaims::new_fused`, called in
  `verifier/reduce.rs::family_claims`) turns a deferred end into a `DeferredPortFamily` of its
  family's kind. `family_claims` registers every such family after its kind's tensor claims
  (`stages/reduce/cycles/family/claims.rs::FamilyClaims::extend_deferred`).
* What the cycle reduction's terminal adds. Its family terminal adds
  $\sum_i \gamma_i\, w_i(r)$ over the deferred families' claims (`evaluate_deferred_ports`,
  `stages/reduce/cycles/family/terminal/evaluate.rs:64`). Here $w_i(r)$ is the weight of claim
  $i$ at the cycle point $r$, read from the deferred segment reads. The claims' values are the
  sent values plus constants, the same as the materialized claims' values. Rust's tests compare
  the two forms (`stages/reduce/ports/batch/tests.rs:612-615` and `tests.rs:820-823`).

So a deferred end changes how the cycle reduction evaluates a tensor claim's weight, not which
claims it proves. In the Lean model the tensor claims are the input `family` of
`exitCycleInput`, and `MembersFromTensors` reads them in either form.

## The Lean port reduction's last check

`Reduce.Ports.General.portProtocol` ends with the check "port terminal has no deferred claim":
the host output's residual is `none`. Rust makes no such check. But the Lean host returns the
residual `(deferredMember shapes).map _` (`Hosted.hostProtocol`). So the check holds exactly
when no member shape of the batch defers. The check is then a fact about the shapes alone.

In the admitted shapes no port member defers. Every concrete port member shape in the library
sets `defers := false`. Examples: the record claim (`Binary.Defs.Records`), the early link
(`Reduce.Ports.Defs.Ported.Link.Early`) and the Xbigint terminal (`Bigint.Defs.Terminal`).
`port_members_no_deferral` proves it for the Epoch1 port batch. A `PortedFamily` takes its
shapes as fields, and no law there excludes a deferring shape.

## What changes in Lean

The exit theorem no longer needs the premise `noDeferral`. A passing run of the port reduction
gives it: `portProtocol_passing_undeferred`. So `checked_ported_through_opening_of_passing`
drops it. And the Lean-only check never fails when no port member defers:
`portProtocol_check_never_fails`. No new output clause is needed for a deferred end, since it
carries the same tensor claims.

## Main results

* `hostProtocol_residual_isNone`, `portProtocol_residual_isNone`: the residual is absent
  exactly when no member shape defers.
* `portProtocol_check_never_fails`: without a deferring shape the last check always passes.
* `portProtocol_passing_undeferred`: a passing run has no deferring shape.
* `checked_ported_through_opening_of_passing`: the port exit, the cycle reduction and the
  opening, without `noDeferral`.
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

section Host

variable {O : OracleBundle}

/-- **Without a deferring shape there is no deferred member.** If no member shape defers, the
host has no member whose final claim it leaves as a residual.

Why the premise is there. `undeferred` is the Rust fact that a port member's terminal always
returns a term, never `None`.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::FamilyCheck`,
`crates/binary-jolt-verifier/src/stages/engine.rs::Hosted` -/
theorem deferredMember_eq_none_of_undeferred {shapes : List MemberShape}
    (undeferred : ∀ s ∈ shapes, s.defers = false) : deferredMember shapes = none := by
  unfold deferredMember
  rw [List.find?_eq_none]
  intro member _
  simpa using undeferred _ (List.getElem_mem member.isLt)

/-- **The host returns a residual exactly when a member defers.** On every run, the host
output's residual is absent if and only if no member shape defers.

How to read it. `r.2.1` is the run's output, and `r.2.1.2.2.2.2` its residual. The host builds
the residual as `(deferredMember shapes).map _`, so only the shapes decide whether it is absent.

`crates/binary-jolt-verifier/src/stages/engine.rs::verify` -/
theorem hostProtocol_residual_isNone {shape : NativeShape} {shapes : List MemberShape}
    (native : NativePart O shape) (members : HostedMembers O shapes)
    (claims : Fin (shape.claimCount + shapes.length) → F128) (d : O.Data)
    (tr : OracleTranscript (hostProtocolSpec shape shapes)) :
    ((hostProtocol native members claims).eval d tr).2.1.2.2.2.2.isNone =
      (deferredMember shapes).isNone := by
  unfold hostProtocol
  rw [← Generic.Transcript.append_split
    (Batching.combineClaimsProtocolSpec (Fin (shape.claimCount + shapes.length) → F128))
    (fun _ => PFunctor.FreeM.append (hostRoundsProtocolSpec shape shapes)
      fun _ => hostTerminalProtocolSpec shape shapes) tr, Choreo.eval_bind]
  generalize Generic.Transcript.split _ _ tr = parts
  rcases parts with ⟨⟨weights, ⟨⟩⟩, rest⟩
  rw [← Generic.Transcript.append_split (hostRoundsProtocolSpec shape shapes)
    (fun _ => hostTerminalProtocolSpec shape shapes) rest]
  dsimp only
  erw [Choreo.eval_bind]
  dsimp only
  generalize Generic.Transcript.split _ _ rest = parts
  rcases parts with ⟨tr₁, v, w, ⟨⟩⟩
  exact Option.isNone_map

end Host

section Port

variable {O : OracleBundle} {S : Type} (contracts : PortId → PortFamilyContract O S)
  (ids : List PortId)

/-- **The port reduction returns a residual exactly when a member defers.** On every run of the
port reduction, the host output's residual is absent if and only if no member shape of the
batch defers.

How to read it. `r.2.1.2` is the host output of the run `r`, and `r.2.1.2.2.2.2.2` its
residual. The shapes are the earlier claims' shapes, then the listed families' shapes.

`batch/pipeline.rs::prepare_ports_stream` -/
theorem portProtocol_residual_isNone {shape : NativeShape} (native : NativePart O shape)
    (preceding : List (HostedClaim O)) (nativeTargets : Fin shape.claimCount → F128)
    (statement : S) (d : O.Data) (tr : OracleTranscript
      (portProtocolSpec contracts ids shape (claimShapes preceding))) :
    ((portProtocol contracts ids native preceding nativeTargets statement).eval d
      tr).2.1.2.2.2.2.2.isNone =
      (deferredMember (claimShapes preceding ++ portShapes contracts ids)).isNone := by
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
  generalize hrun : (hostProtocol native _ _).eval mid body = run
  have host := congrArg (fun r => r.2.1.2.2.2.2.isNone) hrun
  rw [hostProtocol_residual_isNone] at host
  obtain ⟨later, result, out⟩ := run
  exact host.symm

/-- **Without a deferring shape the port reduction's last check never fails.** If no member
shape of the batch defers, every run of the port reduction returns no residual. So its check
"port terminal has no deferred claim" passes on every run.

How to read it. Rust makes no such check. This theorem says the Lean check rejects nothing
that Rust accepts, as long as no port member defers. No port member does in Rust.

Why the premise is there. `undeferred` says no shape defers, as the terminal of every port
member returns a term.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::FamilyCheck`,
`crates/binary-jolt-verifier/src/stages/engine.rs::Hosted` -/
theorem portProtocol_check_never_fails {shape : NativeShape} (native : NativePart O shape)
    (preceding : List (HostedClaim O)) (nativeTargets : Fin shape.claimCount → F128)
    (statement : S)
    (undeferred : ∀ s ∈ claimShapes preceding ++ portShapes contracts ids, s.defers = false)
    (d : O.Data) (tr : OracleTranscript
      (portProtocolSpec contracts ids shape (claimShapes preceding))) :
    ((portProtocol contracts ids native preceding nativeTargets statement).eval d
      tr).2.1.2.2.2.2.2.isNone = true := by
  rw [portProtocol_residual_isNone, deferredMember_eq_none_of_undeferred undeferred,
    Option.isNone_none]

/-- **A passing run of the port reduction has no deferred member.** If a run of the port
reduction passes its checks, no member shape of the batch defers.

How to read it. The last check asks for no residual. The residual is absent exactly when no
shape defers (`portProtocol_residual_isNone`). So the passing checks give the fact that the
exit theorem used to take as the premise `noDeferral`. -/
theorem portProtocol_passing_undeferred {shape : NativeShape} (native : NativePart O shape)
    (preceding : List (HostedClaim O)) (nativeTargets : Fin shape.claimCount → F128)
    (statement : S) (d : O.Data) (tr : OracleTranscript
      (portProtocolSpec contracts ids shape (claimShapes preceding)))
    (passed : ∀ chk ∈ ((portProtocol contracts ids native preceding nativeTargets
      statement).eval d tr).1, chk.holds = true) :
    deferredMember (claimShapes preceding ++ portShapes contracts ids) = none :=
  Option.isNone_iff_eq_none.mp ((portProtocol_residual_isNone contracts ids native preceding
    nativeTargets statement d tr).symm.trans
    (portProtocol_undeferred contracts ids native preceding nativeTargets statement d tr passed))

end Port

section Exit

variable {O : OracleBundle} {S A : Type} (contracts : PortId → PortFamilyContract O S)
  (ids : List PortId) (preceding : List (HostedClaim O))

/-- **The port exit, the cycle reduction and the opening are checked, with no deferral
premise.** This is `checked_ported_through_opening` without `noDeferral`. The port reduction's
passing checks give that no member defers (`portProtocol_passing_undeferred`).

How to read it. The exit, the reduction and the opening run as in
`checked_ported_through_opening`. The output test of the whole run is `True`.

Why each premise is there. The premises are those of `checked_ported_through_opening` but
`noDeferral`. A run whose port reduction would hold a residual fails its last check. In Rust no
port member defers, and `portProtocol_check_never_fails` shows the check then never fails.

`crates/binary-jolt-verifier/src/verifier.rs::verify_body`,
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::from_upstream` -/
theorem checked_ported_through_opening_of_passing {p : OracleProtocolSpec}
    [Choreo.HasUniformChallenges p]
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
  refine checked_through_opening_guarded (guard := fun x _ => x.2.2.2.2.2.2.isNone = true ∧
      deferredMember (claimShapes preceding ++ portShapes contracts ids) = none) exit
    (bindPair_keeps keeps fun a d tr => Composition.Full.Schedule.portProtocol_keeps contracts ids
      _ preceding (nativeTargets a) (statement a) d tr) ?_ agree _ ?_
  · exact bindPair_checks_give (guard := fun (_ : A) (b : PortOutput contracts ids ×
      HostOutput (bytecodeShape admitted) (claimShapes preceding ++ portShapes contracts ids)) =>
        b.2.2.2.2.2.isNone = true ∧
          deferredMember (claimShapes preceding ++ portShapes contracts ids) = none) data
      fun a d tr passed =>
        ⟨portProtocol_undeferred contracts ids _ preceding (nativeTargets a) (statement a) d tr
          passed,
        portProtocol_passing_undeferred contracts ids _ preceding (nativeTargets a) (statement a)
          d tr passed⟩
  · intro x holds guard
    exact cyclesCoverExit_hosted contracts ids preceding view sh trace native occupancy points
      coefficients upstream added family statement checkedOut data rows guard.2 memory members x
      holds guard.1

end Exit

end BinaryJoltQed.Piop.Binary
