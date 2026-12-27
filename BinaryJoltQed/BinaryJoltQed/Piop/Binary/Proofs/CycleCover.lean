import BinaryJoltQed.Piop.Binary.Defs.CycleProjection
import BinaryJoltQed.Piop.Binary.Proofs.OpenedExit
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Reduction
import BinaryJoltQed.Piop.Memory.Bytecode.Proofs.Configured
import BinaryJoltQed.Piop.Reduce.Cycles.Proofs.Refinement

/-!
# True cycle input claims cover the port exit's output test

`checked_through_opening` closes the port exit with the cycle reduction and the opening. It needs
`CyclesCoverExit project post data`: true cycle input claims at `project x` make `post x` true.
This file takes `project := exitCycleInput` and proves that premise clause by clause.

## The clauses

The port exit's output test asks two things of an output `x`: the memory read's output test, and
`PortedHostTrue`, which is the host output language `Hosted.hostOutputLanguage`. That language has
three clauses.
* The native value is the true address claim at the bytecode address point. The cycle reduction's
  address claim gives it: `nativeValues_of_cycleClaims`.
* Each member's outputs are its true outputs. The cycle reduction reads them as tensor claims.
  How a family's outputs become tensor claims depends on the family. `MembersFromTensors` names
  that fact.
* The residual is present exactly when a member defers. No member of the port reduction defers,
  and the port reduction's final check rejects a residual. The cycle reduction does not read the
  residual. So this clause comes from the port reduction's check, not from the cycle claims:
  `residual_of_undeferred`, used through `checked_through_opening_guarded`.

The memory read's output test is a fact about the earlier stages. It stays a premise of the same
form, `CyclesCoverExit`.

## Main results

* `checked_guarded`: an output test may assume any fact that the passing checks imply.
* `checked_through_opening_guarded`: `checked_through_opening` with such a fact.
* `nativeValues_of_cycleClaims`, `residual_of_undeferred`: two clauses of the host language.
* `cyclesCoverExit_hosted`: the premise of `checked_through_opening_guarded` for the port exit.
* `bindPair_checks_give`, `portProtocol_undeferred`: a passing run of the port exit has no
  residual. This is the fact `implied` of `checked_through_opening_guarded`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Interaction Verifier.Transcript Hosted
open Router.Slots (Checked Errors)
open Memory.Bytecode.HostComposition (errors)
open Reduce.Cycles (TableView BatchShape ConfiguredInput InputClaimsHold StageInput
  AddedColumnClaim TensorClaim familySize foldOf pointOf sheetZero reduceCycles
  reduceCyclesRoundError familyDeferred reduceCycles_input_claims_iff)
open Openings (ColumnAccess configuredOpening openingRoundError)
open Memory.Bytecode (NativeConfiguration Occupancy Points addedDraws bytecodeShape bytecodeNative
  configuredAddressClaimAt configuredFoldTable)
open Protocol.EvalContext (mleAt)

section Guard

variable {O M : OracleBundle} {A : Type} {p : OracleProtocolSpec} [Choreo.HasUniformChallenges p]

/-- **An output test may assume what the passing checks imply.** Let every run whose checks pass
give the fact `guard`. Then a certificate with output test `post` is also one with output test
"`guard` implies `post`".

How to read it. `Checked` asks a run to pass its checks and its output test. When the checks
give `guard`, the two output tests accept the same runs. -/
theorem checked_guarded {s : Choreo .oracle (.base O) M Unit Unit A p} {d : O.Data}
    {state : Prop} {post guard : A → M.Data → Prop} {err : Errors p}
    (cert : Checked s d state post err)
    (implied : ∀ tr, (∀ chk ∈ (s.eval d tr).1, chk.holds = true) →
      guard (s.eval d tr).2.1 (s.eval d tr).2.2) :
    Checked s d state (fun a e => guard a e → post a e) err := by
  obtain ⟨tree⟩ := cert
  exact ⟨tree.weaken id fun tr h => ⟨h.1, h.2 (implied tr h.1)⟩⟩

end Guard

section Tail

variable {admitted : Verifier.Admitted} {O : OracleBundle} {view : TableView admitted O}
  {sh : BatchShape admitted}

/-- **`checked_through_opening` with a fact the first step's checks give.** True cycle input
claims need to give the output test only on outputs that pass the step's checks.

How to read it. `guard` is a fact about the step's output, such as "no residual". `implied` says
every run that passes the step's checks has it. `covers` may then assume `guard`.

Why each premise is there. `first`, `keeps` and `agree` are as in `checked_through_opening`.
`implied` lets `covers` skip outputs that the step's checks reject.

`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem checked_through_opening_guarded {p : OracleProtocolSpec} [Choreo.HasUniformChallenges p]
    {X : Type} {s : Choreo .oracle (.base O) O Unit Unit X p} {data : O.Data} {state : Prop}
    {post guard : X → O.Data → Prop} {err : Errors p}
    (first : Checked s data state post err) (keeps : ∀ tr, (s.eval data tr).2.2 = data)
    (implied : ∀ tr, (∀ chk ∈ (s.eval data tr).1, chk.holds = true) →
      guard (s.eval data tr).2.1 (s.eval data tr).2.2)
    {access : ColumnAccess view} (agree : access.Agrees) (project : X → ConfiguredInput view sh)
    (covers : CyclesCoverExit project (fun x e => guard x e → post x e) data) :
    Checked (s.bind fun x => (reduceCycles view sh (project x)).bind
        (configuredOpening view sh access)) data state (fun _ _ => True)
      (errors err (errors (reduceCyclesRoundError view sh)
        (openingRoundError view (familyDeferred view sh)))) :=
  checked_through_opening (checked_guarded first implied) keeps agree project covers

end Tail

section Clauses

variable {admitted : Verifier.Admitted} {O : OracleBundle}

private theorem unpack_point {n : ℕ} (x : Fin n → F128) : pointOf (Vector.ofFn x) = x := by
  funext i
  simp [pointOf]

/-- **The cycle reduction's address claim gives the host's native value.** If the cycle input
claims hold at `exitCycleInput`, the bytecode host's native value is the true address claim at
the bytecode address point.

How to read it. `x.2.2.2.2.1` is the native value of the host output `x.2.2`. The right side is
the bytecode native part's value on the trace, at the tail of the host point.

Why each premise is there. `rows` says the cycle reduction reads the same trace as the bytecode
batch: sheet zero of its rows is the trace table.

`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::from_upstream` -/
theorem nativeValues_of_cycleClaims {A P : Type} {shapes : List MemberShape}
    (view : TableView admitted O) (sh : BatchShape admitted) (trace : O.Data → BitTable admitted)
    (native : NativeConfiguration admitted) (occupancy : Occupancy) (points : A → Points admitted)
    (coefficients : A → Fin (17 + addedDraws native occupancy) → F128)
    (upstream : A → UpstreamCycleClaims)
    (added : A → Fin sh.addedCount → AddedColumnClaim view.traceColumns)
    (family : A → P → HostOutput (bytecodeShape admitted) shapes → Fin (familySize sh) →
      TensorClaim view) (data : O.Data)
    (rows : (fun j => sheetZero (view.traceRow data j)) = fieldTable (trace data))
    (x : A × (P × HostOutput (bytecodeShape admitted) shapes))
    (holds : InputClaimsHold view sh
      (exitCycleInput view sh native occupancy points coefficients upstream added family x) data) :
    x.2.2.2.2.1 = (bytecodeNative trace native occupancy (points x.1) (coefficients x.1)).values
      data (tailPoint (bytecodeShape admitted).rounds x.2.2.1) := by
  funext i
  obtain rfl : i = (0 : Fin 1) := Fin.fin_one_eq_zero i
  obtain ⟨canonical, -⟩ := (reduceCycles_input_claims_iff view sh Composition.cycleInputUpstream
    (exitCycleInput view sh native occupancy points coefficients upstream added family x)
    data).mp holds
  let output := hostedBytecodeOutput native occupancy (points x.1) (coefficients x.1) x.2.2
  have folds : foldOf (hostedCycleRecord (upstream x.1) output) = fun group =>
      mleAt output.aBc (configuredFoldTable admitted native occupancy output.points
        output.coefficients group) := by
    funext group
    cases group <;> simp only [foldOf, hostedCycleRecord, Composition.bytecodeFolds,
      Vector.getElem_ofFn] <;> rfl
  have addr := canonical.1
  change output.addressClaim = configuredAddressClaimAt admitted native occupancy output.points
    output.coefficients output.aBc (trace data)
  rw [Memory.Bytecode.configured_address_claim_eq_opening admitted native occupancy output.points
      output.coefficients output.aBc (trace data),
    Memory.Bytecode.configuredFoldsAt_eq_foldTables native occupancy output.points output.coefficients output.aBc, ← rows, ← folds,
    ← unpack_point output.points.r₃, ← unpack_point output.points.r₄,
    ← unpack_point output.points.r₅, ← unpack_point output.aBc]
  exact addr

/-- **Without a deferring member, an absent residual is the true residual.** The residual clause
of the host language holds when no member defers and the residual is absent.

How to read it. `out.2.2.2.2` is the host output's residual. `deferredMember shapes = none` says
no member defers. The port reduction's final check makes the residual absent.

Why each premise is there. `noDeferral` makes the language ask for no residual. `undeferred` is
the port reduction's final check on the host output.

Rust makes no such check. A port endpoint holds a residual only when its family defers
(`EndpointField::deferred` is an `Option`). The cycle reduction's family terminal evaluates it.
`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::EndpointField`,
`stages/reduce/cycles/family/terminal/evaluate.rs::TerminalPlan::evaluate`
(`evaluate_deferred_ports`) -/
theorem residual_of_undeferred {shape : NativeShape} {shapes : List MemberShape}
    (members : HostedMembers O shapes) (data : O.Data) (out : HostOutput shape shapes)
    (noDeferral : deferredMember shapes = none) (undeferred : out.2.2.2.2.isNone = true) :
    out.2.2.2.2 = (deferredMember shapes).map fun member =>
      memberWeight out.2.1 member *
        idleScale (hostRounds shape shapes - (shapes.get member).windowLength) out.1 *
        MvPolynomial.eval (tailPoint (shapes.get member).windowLength out.1)
          ((members member).summand data) := by
  rw [noDeferral, Option.map_none]
  exact Option.isNone_iff_eq_none.mp undeferred

/-- **True tensor claims give the members' outputs.** If every tensor claim of `project x` is
true, each member of the host reports its true outputs at its own point.

How to read it. `host x` is the host output inside `x` and `members x` its members. The
conclusion is the member clause of `Hosted.hostOutputLanguage`.

Why it is a premise. The cycle reduction reads each family's outputs as tensor claims. Rust builds
them family by family (`PortClaims::new_fused`, `FamilyClaims::extend_*`). Each family's
contract must show that its tensor claims determine its outputs.

`crates/binary-jolt-verifier/src/verifier/reduce.rs::family_claims` -/
def MembersFromTensors {X : Type} {view : TableView admitted O} {sh : BatchShape admitted}
    {shape : NativeShape} {shapes : List MemberShape} (project : X → ConfiguredInput view sh)
    (host : X → HostOutput shape shapes) (members : X → HostedMembers O shapes)
    (data : O.Data) : Prop :=
  ∀ x, (∀ i, ∑ j, ∑ z, ((project x).family i).weight j z * view.cells data j z =
      ((project x).family i).value) →
    ∀ member, (host x).2.2.2.1 member =
      (members x member).outputs data (tailPoint (shapes.get member).windowLength (host x).1)

end Clauses

section Exit

open Reduce.Ports (HostedClaim claimShapes)
open Reduce.Ports.General
open BinaryJoltQed.Piop.Ports (PortId)

variable {admitted : Verifier.Admitted} {O : OracleBundle} {S A : Type}
  (contracts : PortId → PortFamilyContract O S) (ids : List PortId)
  (preceding : List (HostedClaim O))

/-- **True cycle input claims cover the port exit's output test.** Take the cycle reduction's
input `exitCycleInput`. On an output without a residual, true cycle input claims give the memory
read's output test and a true host output.

How to read it. The output `x` is the memory read's output `x.1`, the port packet `x.2.1` and the
host output `x.2.2`. The guard `x.2.2.2.2.2.2.isNone` is the port reduction's final check. The
conclusion is `CyclesCoverExit` for the output test of the port exit, under that guard.

Why each premise is there.
* `rows`: the cycle reduction reads the bytecode batch's trace. It gives the native value.
* `noDeferral`: no member defers. With the guard it gives the residual clause.
* `memory`: true cycle input claims give the memory read's output test.
* `members`: true tensor claims give each member's outputs.

`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::from_upstream` -/
theorem cyclesCoverExit_hosted (view : TableView admitted O) (sh : BatchShape admitted)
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
      (exitCycleInput (shapes := claimShapes preceding ++ portShapes contracts ids) view sh native
        occupancy points coefficients upstream added family)
      (fun x => x.2.2) (fun x => membersAt contracts ids preceding (statement x.1) x.2.1.draws)
      data) :
    CyclesCoverExit
      (exitCycleInput (shapes := claimShapes preceding ++ portShapes contracts ids) view sh native
        occupancy points coefficients upstream added family)
      (fun x e => x.2.2.2.2.2.2.isNone = true → checkedOut x.1 data ∧
        PortedHostTrue contracts ids
          (bytecodeNative trace native occupancy (points x.1) (coefficients x.1)) preceding
          (statement x.1) x.2 e) data := by
  intro x holds undeferred
  refine ⟨memory x holds, ?_, members x holds.2.2.2.2.2.1, ?_⟩
  · exact nativeValues_of_cycleClaims view sh trace native occupancy points coefficients upstream
      added family data rows x holds
  · exact residual_of_undeferred _ data x.2.2 noDeferral undeferred

end Exit

section Undeferred

open PFunctor
open Router.Slots (bindPair)
open Reduce.Ports (HostedClaim claimShapes)
open Reduce.Ports.General
open BinaryJoltQed.Piop.Ports (PortId)

/-- **A pair of steps passes on a fact its second step's checks give.** Let every run of
`k a` that passes its checks give `guard a` on its output. Then every run of `bindPair s k`
that passes its checks gives `guard` on its output pair.

How to read it. `(bindPair s k).eval data tr` is the run on the transcript `tr`: its checks,
its output pair and its data. The checks of `k a` are among the checks of the pair.

Why the premise is there. `second` must hold at every datum and transcript, since `k a` runs on
the data and the transcript tail that `s` leaves. -/
theorem bindPair_checks_give {O : OracleBundle} {A B : Type} {p q : OracleProtocolSpec}
    {s : Choreo .oracle (.base O) O Unit Unit A p}
    {k : A → Choreo .oracle (.base O) O Unit Unit B q} {guard : A → B → Prop} (data : O.Data)
    (second : ∀ a d tr, (∀ chk ∈ ((k a).eval d tr).1, chk.holds = true) →
      guard a ((k a).eval d tr).2.1) :
    ∀ tr, (∀ chk ∈ ((bindPair s k).eval data tr).1, chk.holds = true) →
      guard ((bindPair s k).eval data tr).2.1.1 ((bindPair s k).eval data tr).2.1.2 := by
  intro tr
  obtain ⟨first, tail, rfl⟩ : ∃ (first : OracleTranscript p)
      (tail : OracleTranscript (FreeM.append q fun _ => OracleProtocolSpec.done)),
      tr = Generic.Transcript.append p (fun _ => FreeM.append q fun _ => OracleProtocolSpec.done)
        first tail :=
    ⟨_, _, (Generic.Transcript.append_split p _ tr).symm⟩
  obtain ⟨body, ⟨⟩, rfl⟩ : ∃ (body : OracleTranscript q)
      (last : OracleTranscript OracleProtocolSpec.done),
      tail = Generic.Transcript.append q (fun _ => OracleProtocolSpec.done) body last :=
    ⟨_, _, (Generic.Transcript.append_split q _ tail).symm⟩
  unfold bindPair
  rw [Choreo.eval_bind]
  generalize s.eval data first = run
  obtain ⟨checks, a, mid⟩ := run
  dsimp only
  rw [Choreo.eval_bind]
  have given := second a mid body
  generalize (k a).eval mid body = run at given ⊢
  obtain ⟨later, b, out⟩ := run
  intro passed
  exact given fun chk h => passed chk (List.mem_append_right _ (List.mem_append_left _ h))

variable {O : OracleBundle} {S : Type} (contracts : PortId → PortFamilyContract O S)
  (ids : List PortId)

/-- **A passing run of the port reduction has no residual.** The port reduction's last check
rejects a host output with a residual.

How to read it. `r.2.1.2` is the host output of the run `r`, and `r.2.1.2.2.2.2.2` its residual.

Rust makes no such check: `prepare_ports` does not test the residual. A port endpoint holds a
residual only when its family defers, and the cycle reduction's family terminal evaluates it.
`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::EndpointField`,
`stages/reduce/cycles/family/terminal/evaluate.rs::TerminalPlan::evaluate`
(`evaluate_deferred_ports`) -/
theorem portProtocol_undeferred {shape : NativeShape} (native : NativePart O shape)
    (preceding : List (HostedClaim O)) (nativeTargets : Fin shape.claimCount → F128)
    (statement : S) (d : O.Data) (tr : OracleTranscript
      (portProtocolSpec contracts ids shape (claimShapes preceding))) :
    (∀ chk ∈ ((portProtocol contracts ids native preceding nativeTargets statement).eval d tr).1,
      chk.holds = true) →
    ((portProtocol contracts ids native preceding nativeTargets statement).eval d
      tr).2.1.2.2.2.2.2.isNone = true := by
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
  intro passed
  exact of_decide_eq_true
    (passed _ (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)))

end Undeferred

end BinaryJoltQed.Piop.Binary
