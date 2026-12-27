import BinaryJoltQed.Piop.Composition.Full.Interface.Proof
import BinaryJoltQed.Piop.Composition.Full.Spine.Bigint.TailCertificate
import BinaryJoltQed.Piop.Integer.Proofs.Bigint.KeepsData

/-!
# The Xbigint exchange before `spartan.outer`, certified

Before `spartan.outer` the verifier runs the Xbigint front where the shape has one, then, where
the family has records, the advice claims' check and the registration's two draws
(`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`, `:126` to `:167`).
This file composes their certificates along `BigintParts.outerExchange`: the front's
(`BigintParts.front_checked`), the check's (`BigintParts.checked_check`) and the registration's
(`BigintParts.registration_checkedAt_rows`). The front hands on the truth of its native
endpoints, which is the registration's start claim on them, and the claim `deferred` of its other
leaves. The registration ends with the router's sum over the slot gathers
(`BigintParts.gathersOf`), which `router.slots` and `router.cycles` check.

## What stays unproved

* `BigintParts.TailKeeps`: the front's tail returns the host's data it starts from. The head
  does (`Integer.FrontContext.bitzFront_keepsData`), so the front does (`front_keeps`); the tail
  is a field of the parts, so its run on the data is not known. A tail that runs on a
  projection of the host's bundle keeps it (`tailKeeps_of_hosted`).
* `BigintParts.OuterRoute.lifts`: the whole verifier certifies what this exchange certifies.
  Between the registration and the record phase the host runs `spartan.outer` and the router
  stages, in which the slot gathers and the cycle member are registered; the record phase and
  the increment read follow (`BigintParts.records_checkedAt_increment`). No Lean statement runs
  these host stages as one script, so the step from this exchange to `Host.remaining` is the
  one statement that is missing, as `Products.ProductSegment.Lifts` is for the products.

## Main definitions

* `BigintParts.MembershipsHold`, `BigintParts.outerStart`: what the exchange certifies.
* `BigintParts.RegistrationCloses`, `BigintParts.outerPost`: what it hands on.
* `BigintParts.OuterRoute`: the facts at one shape that give the `route` of `BigintParts.proof`.

## Main results

* `BigintParts.registrationStep_checked`: the advice claims' check and the registration are
  certified at the registration's ledger rows, from true native endpoints and memberships.
* `BigintParts.front_keeps`: the front returns the host's data where its tail does.
* `BigintParts.outerExchange_keepsData`: so does the whole exchange before `spartan.outer`.
* `BigintParts.outerExchange_checked`: the exchange before `spartan.outer` is certified.
* `BigintParts.sound_of_outer`: the `sound` field at one shape, from an `OuterRoute`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine.BigintParts

open scoped ENNReal
open Interactive Interaction Verifier.Transcript
open Spec.Full.Epoch1 (Shape)
open Schedule (Addon)
open Router.Slots (Checked Errors)
open VirtualOperands (Weight)
open BinaryJoltQed.Piop.Bigint (ClassRecords pointCoordinates splitPoints GathersClose)
open Integer (IntegerEquationsHold)
open Ledger.Epoch1 (coordinates)

section Generic

variable {O : OracleBundle} {R Y Z T : Type}

/-- A claim on a gated value: `p` of the value where the flag holds, `q` elsewhere. -/
def gateClaim {X : Type} : (on : Bool) → (X → Prop) → Prop → Gate on X → Prop
  | true, p, _, x => p x
  | false, _, q, _ => q

/-- The errors of a gated spec: `err` where the flag holds, none elsewhere. -/
def gateErrors {q : OracleProtocolSpec} : (on : Bool) → Errors q → Errors (gateSpec on q)
  | true, err => err
  | false, _ => fun _ => 0

/-- The challenges of two gated specs in a row, then the empty spec, are uniform draws. -/
@[instance_reducible]
def gatedPairUniform (qF qG : OracleProtocolSpec) [uF : Choreo.HasUniformChallenges qF]
    [Choreo.HasUniformChallenges qG] (b₁ b₂ : Bool) :
    Choreo.HasUniformChallenges ((gateSpec b₁ qF).append fun _ =>
      (gateSpec b₂ qG).append fun _ => OracleProtocolSpec.done) :=
  @Choreo.HasUniformChallenges.append _ _ (@gateSpec_uniform _ uF b₁) fun _ =>
    @Choreo.HasUniformChallenges.append _ _ (gateSpec_uniform _ b₂) fun _ => inferInstance

/-- The errors of two gated stages in a row, then the hand-off. -/
def gatedPairErrors {qF qG : OracleProtocolSpec} (b₁ b₂ : Bool) (errF : Errors qF)
    (errG : Errors qG) :
    Errors ((gateSpec b₁ qF).append fun _ =>
      (gateSpec b₂ qG).append fun _ => OracleProtocolSpec.done) :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (gateSpec b₁ qF)
    (fun _ => (gateSpec b₂ qG).append fun _ => OracleProtocolSpec.done) (gateErrors b₁ errF)
    fun _ => combineDraw (m := fun _ => ℝ≥0∞) oracleRoles (gateSpec b₂ qG)
      (fun _ => OracleProtocolSpec.done) (gateErrors b₂ errG) fun _ _ => 0

/-- A script that returns the data it starts from keeps its certificate with the end claim read
at that data. -/
theorem checked_kept {A : Type} {p : OracleProtocolSpec} [Choreo.HasUniformChallenges p]
    {s : Choreo .oracle (.base O) O Unit Unit A p} {d : O.Data} {state : Prop}
    {post : A → O.Data → Prop} {err : Errors p} (hKeeps : ∀ tr, (s.eval d tr).2.2 = d)
    (cert : Checked s d state post err) : Checked s d state (fun a _ => post a d) err := by
  obtain ⟨tree⟩ := cert
  exact ⟨tree.weaken id fun tr h => ⟨h.1, Eq.mp (congrArg (post _) (hKeeps tr).symm) h.2⟩⟩

/-- A claim fixed before a script is certified by every script, as its own end claim. -/
theorem checked_const {M : OracleBundle} {A : Type} {p : OracleProtocolSpec}
    [Choreo.HasUniformChallenges p] (s : Choreo .oracle (.base O) M Unit Unit A p) (d : O.Data)
    (c : Prop) (err : Errors p) : Checked s d c (fun _ _ => c) err := by
  by_cases h : c
  · exact Checked.of_holds h
  · exact Checked.impossible fun _ hc => h hc

/-- **Two gated stages in a row, the second reading the first, are certified.** Where `b₁`
holds, the first stage `F` carries `S` to `midR ∧ midK` of its result, and returns its data.
Where `b₂` holds, the second stage carries `midR y` to `post y`. Then the pair carries `S`,
where `b₁` holds, to `midK` and, where `b₂` holds, `post` (`midR` elsewhere). `b₂` implies `b₁`:
where the second stage runs, so does the first. The claims `midR`, `midK` and `post` are read at
the data that the pair starts from. -/
theorem gatedPair_checked {qF qG : OracleProtocolSpec} [uF : Choreo.HasUniformChallenges qF]
    [uG : Choreo.HasUniformChallenges qG] (b₁ b₂ : Bool) (hb : b₂ = true → b₁ = true)
    (F : StageExchange O R (Y × T) qF) (G : Y → T → StageExchange O R (Z × T) qG) (y₀ : Y)
    (t : T) (r : R) (d : O.Data) {S : Prop} {midR midK : Y → Prop} {post : Y → Z → Prop}
    {errF : Errors qF} {errG : Errors qG}
    (hKeeps : b₁ = true → ∀ tr, ((F.protocol r).eval d tr).2.2 = d)
    (hF : b₁ = true → Checked (F.protocol r) d S (fun out _ => midR out.1 ∧ midK out.1) errF)
    (hG : b₂ = true → ∀ y t',
      Checked ((G y t').protocol r) d (midR y) (fun out _ => post y out.1) errG) :
    letI := gatedPairUniform qF qG b₁ b₂
    Checked (((gateExchange b₁ (fun _ => F) t).protocol r).bind fun gf =>
        let f := Gate.getD b₁ y₀ gf.1
        ((gateExchange b₂ (fun _ => G f gf.2) gf.2).protocol r).bind fun gt =>
          Choreo.done ((f, gt.1), gt.2) (OracleMap.id _)) d (b₁ = true → S)
      (fun out _ => midK out.1.1 ∧ gateClaim b₂ (post out.1.1) (midR out.1.1) out.1.2)
      (gatedPairErrors b₁ b₂ errF errG) := by
  cases b₁ with
  | false =>
    let := gatedPairUniform qF qG false b₂
    exact Checked.of_holds fun h => absurd h Bool.false_ne_true
  | true =>
    let : Choreo.HasUniformChallenges (gateSpec true qF) := uF
    let : Choreo.HasUniformChallenges
        ((gateSpec b₂ qG).append fun _ => OracleProtocolSpec.done) :=
      @Choreo.HasUniformChallenges.append _ _ (gateSpec_uniform _ b₂) fun _ => inferInstance
    refine Checked.bind_of_keeps ((hF rfl).weaken (fun h _ => h) fun _ _ h => h) (hKeeps rfl)
      fun a => ?_
    cases b₂ with
    | false =>
      by_cases h : midR a.1 ∧ midK a.1
      · exact Checked.of_holds h
      · exact Checked.impossible fun _ hp => h ⟨hp.2, hp.1⟩
    | true =>
      let : Choreo.HasUniformChallenges (gateSpec true qG) := uG
      refine Checked.bind (((hG rfl a.1 a.2).and (checked_const _ d (midK a.1) _)).weaken id
        fun _ _ h => h) fun gt _ => ?_
      by_cases h : post a.1 gt.1 ∧ midK a.1
      · exact Checked.of_holds h
      · exact Checked.impossible fun _ hp => h ⟨hp.2, hp.1⟩

variable {X : Type} {n : ℕ}

/-- **The registration is certified at its ledger rows, at vector sizes given by equations.**
This is `registration_checkedAt_rows` where the spec's sizes `P` and `G` equal the classes'
point coordinates and the endpoints and classes' coefficient count only up to the equations
`hPc` and `hGc`; the drawn vectors are read through them. -/
theorem registration_checkedAt_sizes (records : Ledger.Full.BigintRecords) (logT : ℕ)
    (classes : Fin n → ClassRecords O)
    (hValid : ∀ j, ∀ record < (classes j).reduction.live, (classes j).pointer record < 2 ^ logT)
    (advice imm : O.Data → Weight F128) (data : O.Data) {E P G : ℕ}
    (residuals : Fin E → F128) (other : F128) (classesOk : Bool) (x : X)
    (after : (Fin P → F128) → (Fin G → F128) → T) (r : R)
    (hPc : pointCoordinates classes = P) (hGc : E + 2 * n = G)
    (hP : coordinates (bigintPointGroups records) = P)
    (hG : records.endpoints + 2 * records.classes.length = G) (hPos : G ≠ 0)
    (hLog : ∀ j, ∃ c ∈ records.classes, c.logRecords = (classes j).reduction.logRecords) :
    Checked ((registrationExchange (O := O) (R := R) P G classesOk x after).protocol r) data
      ((∀ e, residuals e = 0) ∧ ∀ j, (classes j).MembershipHolds (advice data) (imm data))
      (fun out _ => GathersClose logT classes
        (splitPoints classes fun k => out.1.1.1 (Fin.cast hPc k)) advice imm data residuals
        other fun k => out.1.1.2 (Fin.cast hGc k))
      (ledgerError records.registrationEvents (bigintRegistrationProtocolSpec P G)) := by
  subst hPc hGc
  exact registration_checkedAt_rows records logT classes hValid advice imm data residuals other
    classesOk x after r hP hG hPos hLog

end Generic

variable {H : HostObjects} (C : BigintParts H)

/-- **Every occupied class's records are members of the source tables**: the registration's
start claim on the classes (`Bigint.ClassRecords.MembershipHolds`). -/
def MembershipsHold (s : Shape) (i : H.Instance s) (d : (H.Bundle s).Data) : Prop :=
  ∀ j, (C.classes s i j).MembershipHolds (C.advice s d) (C.imm s d)

/-- **The router's sum closes with the slot gathers**: the residuals of the four Xbigint gathers
at the registration's draws `reg`, plus the residual `other` of the rest of the router, sum to
zero. `router.slots` and `router.cycles` check this sum.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
def RegistrationCloses (s : Shape) (i : H.Instance s) (f : C.Fronted s) (d : (H.Bundle s).Data)
    (other : F128) (reg : C.Registered s) : Prop :=
  ((C.gathersOf s i f reg).gathers.map fun g => g.residual s.core.logT d).sum + other = 0

/-- **Zero residuals make the native endpoints true**: the converse of
`endpointResiduals_eq_zero`. -/
theorem endpointsTrue_of_residuals {s : Shape} {i : H.Instance s} {f : C.Fronted s}
    {d : (H.Bundle s).Data} (h : ∀ e, C.endpointResiduals s i f d e = 0) :
    C.EndpointsTrue s i f d := fun _ he => by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
  exact h ⟨k, hk⟩

/-- **The front returns the host's data it starts from**, where the shape has an Xbigint front:
on every route, data and transcript the run of the front ends with the data it started from.
`front_keeps` proves it from `TailKeeps`.
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream` -/
def FrontKeeps : Prop :=
  ∀ s, frontRuns s = true → ∀ (i : H.Instance s) (t : H.Transcript s) (v : H.Draws s .beforeOuter)
    (r : H.Route s) (d : (H.Bundle s).Data) tr, (((C.front s i t v).protocol r).eval d tr).2.2 = d

/-- **The front's tail returns the host's data it starts from.** The tail is a field of the parts,
so this is a premise; a tail that runs on a projection of the host's bundle has it
(`tailKeeps_of_hosted`), as the lone tail does (`FrontTail.loneExchange`). Where the shape has an
Xbigint front, at every bit query, transcript and route the tail's run ends with the data it started
from. The tail receives the auxiliary payload (`crates/binary-jolt-verifier/src/bitz/front.rs:439`,
`auxiliary::commit_stream`), an oracle that the host's bundle does not hold; the tail reads it from
the transcript and hands the host's bundle on, and the claims on the auxiliary leaves go to
`deferred` (`crates/binary-jolt-verifier/src/bitz/leaves.rs::NormalizedLeaves`). -/
def TailKeeps : Prop :=
  ∀ s, frontRuns s = true → ∀ (i : H.Instance s) (q : Integer.BitQuery (C.system s))
    (t : H.Transcript s) (v : H.Draws s .beforeOuter) (r : H.Route s),
    Integer.KeepsData ((C.tail s i q t v).protocol r)

/-- **The front returns the host's data where its tail does**: the head keeps the configured
oracles (`Integer.FrontContext.bitzFront_keepsData`), and the tail keeps them by `keeps`. -/
theorem front_keeps (keeps : C.TailKeeps) : C.FrontKeeps := fun s hs i t v r =>
  Integer.KeepsData.bind (Integer.FrontContext.bitzFront_keepsData _ _ ())
    fun q => keeps s hs i q (C.afterHead s t q) v r

/-- **A gated exchange keeps the data where its exchange does**: off, it is the empty exchange,
which hands the data on. -/
theorem _root_.BinaryJoltQed.Piop.Composition.Full.Spine.gateExchange_keepsData
    {O : OracleBundle} {R X T : Type} {q : OracleProtocolSpec} :
    (on : Bool) → (e : on = true → StageExchange O R (X × T) q) → (t : T) →
    (∀ h r, Integer.KeepsData ((e h).protocol r)) →
    ∀ r, Integer.KeepsData ((gateExchange on e t).protocol r)
  | true, _, _, keeps, r => keeps rfl r
  | false, _, _, _, _ => fun _ _ => rfl

/-- **The advice claims' check and the registration keep the host's data**: they draw, check
and return, and send no oracle.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
theorem registrationStep_keepsData (s : Shape) (i : H.Instance s) (f : C.Fronted s)
    (t : H.Transcript s) (r : H.Route s) :
    Integer.KeepsData ((C.registrationStep s i f t).protocol r) := fun _ _ => rfl

/-- **The exchange before `spartan.outer` keeps the host's data where the front's tail does**:
the front keeps it (`front_keeps`), and so do the check and the registration. -/
theorem outerExchange_keepsData (keeps : C.TailKeeps) (s : Shape) (i : H.Instance s)
    (t : H.Transcript s) (v : H.Draws s .beforeOuter) (r : H.Route s) :
    Integer.KeepsData ((C.outerExchange s i t v).protocol r) :=
  Integer.KeepsData.bind
    (gateExchange_keepsData _ _ _ (fun h r d tr => C.front_keeps keeps s h i t v r d tr) r)
    fun _ => Integer.KeepsData.bind
      (gateExchange_keepsData _ _ _ (fun _ r => C.registrationStep_keepsData s i _ _ r) r)
      fun _ _ _ => rfl

/-- **The advice claims' check and the registration are certified at the registration's ledger
rows.** From true native endpoints (`EndpointsTrue`) and true memberships, the step ends with
the router's sum over the slot gathers only after a bad draw, for every residual `other` of the
rest of the router fixed before the draw.

Why each premise: `hValid` is the classes' pointers inside the trace, `hPos` a nonempty
coefficient vector and `hLog` the classes' exponents in the ledger, as in
`registration_checkedAt_rows`.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`, `:156-163` (the advice
claims), `crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
theorem registrationStep_checked {s : Shape} (i : H.Instance s) (f : C.Fronted s)
    (t : H.Transcript s) (r : H.Route s) (d : (H.Bundle s).Data) (other : F128)
    (hValid : ∀ j, ∀ record < (C.classes s i j).reduction.live,
      (C.classes s i j).pointer record < 2 ^ s.core.logT)
    (hPos : gatherCount s (C.recordParts s) ≠ 0)
    (hLog : ∀ j, ∃ c ∈ (s.bigintRecords (C.recordParts s)).classes,
      c.logRecords = (C.classes s i j).reduction.logRecords) :
    Checked ((C.registrationStep s i f t).protocol r) d
      (C.EndpointsTrue s i f d ∧ C.MembershipsHold s i d)
      (fun out _ => C.RegistrationCloses s i f d other out.1)
      (ledgerError (s.bigintRecords (C.recordParts s)).registrationEvents (C.registrationSpec s)) :=
  checked_check _ _ ((registration_checkedAt_sizes (s.bigintRecords (C.recordParts s))
    s.core.logT (C.classes s i) hValid (C.advice s) (C.imm s) d (C.endpointResiduals s i f d)
    other _ _ _ r (P := pointCount s (C.recordParts s)) (G := gatherCount s (C.recordParts s))
    (C.classes_points s i) (congrArg (· + _) (C.endpoints_length s i f)) rfl rfl hPos
    hLog).weaken (fun h => ⟨C.endpointsTrue_of_residuals h.1, h.2⟩) fun _ _ h =>
      (BigintGathers.gathersClose_iff s.core.logT (C.sources s) (C.endpoints s i f)
        (C.classes s i) _ (C.advice s) (C.imm s) d other _).mpr h)

/-- **What the exchange before `spartan.outer` certifies**: where the shape has an Xbigint front,
the integer equations on the committed bits and every class's membership. -/
def outerStart (s : Shape) (i : H.Instance s) (d : (H.Bundle s).Data) : Prop :=
  frontRuns s = true → IntegerEquationsHold (C.system s) (C.bits s d) ∧ C.MembershipsHold s i d

/-- **What the exchange before `spartan.outer` hands on**: the claim `deferred` of the front's
other leaves and, where the family has records, the router's sum over the slot gathers; where
it has none, the native endpoints' truth and the memberships. -/
def outerPost (deferred : (s : Shape) → H.Instance s → C.Fronted s → (H.Bundle s).Data → Prop)
    (s : Shape) (i : H.Instance s) (d : (H.Bundle s).Data) (other : F128)
    (out : C.Early s × H.Transcript s) (_ : (H.Bundle s).Data) : Prop :=
  deferred s i out.1.1 d ∧ gateClaim (occupied s) (C.RegistrationCloses s i out.1.1 d other)
    (C.EndpointsTrue s i out.1.1 d ∧ C.MembershipsHold s i d) out.1.2

/-- The errors of the exchange before `spartan.outer`: the front's (`front_checked`), then the
registration's ledger rows. -/
def outerErrors (s : Shape) : Errors (C.outerSpec s) :=
  gatedPairErrors (frontRuns s) (occupied s)
    (combineDraw (m := fun _ => ENNReal) oracleRoles
      (Integer.bitzFrontProtocolSpec (C.source s) (C.system s)) (fun _ => C.tailSpec s)
      (Integer.bitzFrontRoundError (C.source s) (C.system s))
      fun _ => ledgerError (C.tailEvents s) (C.tailSpec s))
    (ledgerError (s.bigintRecords (C.recordParts s)).registrationEvents (C.registrationSpec s))

/-- **The Xbigint exchange before `spartan.outer` is certified.** If the integer equations fail
on the committed bits where the front runs, or a class's membership fails, the exchange accepts
with `outerPost` only after a bad draw: the front's (`front_checked`), then the registration's
(`registrationStep_checked`).

Why each premise: `tail` and `keeps` are the tail's unproved facts (`TailChecked`,
`TailKeeps`); `hFront` that the front runs where the family has records, as Rust rejects a
shape with records and no front; `large` the head's prime bound; `hValid`, `hPos` and `hLog`
those of `registrationStep_checked`.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`,
`:154` (`FrontError::Shape`) -/
theorem outerExchange_checked
    {deferred : (s : Shape) → H.Instance s → C.Fronted s → (H.Bundle s).Data → Prop}
    (tail : C.TailChecked deferred) (keeps : C.TailKeeps) {s : Shape}
    (hFront : occupied s = true → frontRuns s = true)
    (large : ∀ prime hPrime hLarge hFits, C.source s = .fixed prime hPrime hLarge hFits →
      2 ^ (C.system s).logBound ≤ prime)
    (i : H.Instance s) (t : H.Transcript s) (v : H.Draws s .beforeOuter) (r : H.Route s)
    (d : (H.Bundle s).Data) (other : F128)
    (hValid : ∀ j, ∀ record < (C.classes s i j).reduction.live,
      (C.classes s i j).pointer record < 2 ^ s.core.logT)
    (hPos : occupied s = true → gatherCount s (C.recordParts s) ≠ 0)
    (hLog : occupied s = true → ∀ j, ∃ c ∈ (s.bigintRecords (C.recordParts s)).classes,
      c.logRecords = (C.classes s i j).reduction.logRecords) :
    letI := C.outerUniform s
    Checked ((C.outerExchange s i t v).protocol r) d (C.outerStart s i d)
      (C.outerPost deferred s i d other) (C.outerErrors s) :=
  letI := C.frontUniform s
  gatedPair_checked (frontRuns s) (occupied s) hFront (C.front s i t v)
    (fun f t' => C.registrationStep s i f t') (C.unfronted s) t r d
    (midR := fun f => C.EndpointsTrue s i f d ∧ C.MembershipsHold s i d)
    (midK := fun f => deferred s i f d)
    (fun hr => C.front_keeps keeps s hr i t v r d)
    (fun hr => ((checked_kept (C.front_keeps keeps s hr i t v r d)
      (C.front_checked tail hr large i t v r d)).and
        (checked_const _ d (C.MembershipsHold s i d) _)).weaken id
      fun _ _ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩)
    fun ho f t' => C.registrationStep_checked i f t' r d other hValid (hPos ho) (hLog ho)

/-- **The facts at one shape that certify Xbigint's identities through the exchange before
`spartan.outer`.** The first five are those of `outerExchange_checked` at every instance.
Header admission gives `front` and `gathers` (`OuterRoute.ofAdmitted`); `large`, `valid` and
`exponents` read the parts' prime source and classes, which are parameters.

* `identities`: what the exchange certifies gives the identities under `premise`. `Identities`
  is a field of the parts; the lift certifies `outerStart`, so the field holds with no premise
  where `Identities` is `outerStart` (`identities_of_outerStart`).
* `lifts` (unproved): the whole verifier certifies what the exchange certifies, for every
  transcript, draws and router residual it starts at. Between the registration and the record
  phase the host runs `spartan.outer` and the router stages, in which the slot gathers and the
  cycle member are registered (`BigintParts.slotRegistrations`); the record phase and the
  increment read follow (`records_checkedAt_increment`), then `reduce.cycles` and the openings.
  No Lean statement runs these host stages as one script, as for the products
  (`Products.ProductSegment.Lifts`).
`crates/binary-jolt-verifier/src/verifier.rs::verify_body`,
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles`, `:743`
(`RegisteredBigint::prepare`) -/
structure OuterRoute {H : Host} (C : BigintParts H.toHostObjects)
    (deferred : (s : Shape) → H.Instance s → C.Fronted s → (H.Bundle s).Data → Prop) (s : Shape)
    (premise : H.Instance s → (H.Bundle s).Data → Prop) : Prop where
  /-- The front runs where the family has records. -/
  front : occupied s = true → frontRuns s = true
  /-- A fixed prime is at least $2^D$. -/
  large : ∀ prime hPrime hLarge hFits, C.source s = .fixed prime hPrime hLarge hFits →
    2 ^ (C.system s).logBound ≤ prime
  /-- The classes' pointers are inside the trace. -/
  valid : ∀ i j, ∀ record < (C.classes s i j).reduction.live,
    (C.classes s i j).pointer record < 2 ^ s.core.logT
  /-- The registration's coefficient vector is not empty. -/
  gathers : occupied s = true → gatherCount s (C.recordParts s) ≠ 0
  /-- The classes' record exponents are the ledger's. -/
  exponents : occupied s = true → ∀ i j, ∃ c ∈ (s.bigintRecords (C.recordParts s)).classes,
    c.logRecords = (C.classes s i j).reduction.logRecords
  /-- What the exchange certifies gives the identities under `premise`. -/
  identities : ∀ i d, C.outerStart s i d → premise i d → C.Identities s i d
  /-- The whole verifier certifies what the exchange certifies (unproved). -/
  lifts : ∀ i d, (∀ t v other,
      letI := C.outerUniform s
      Checked ((C.outerExchange s i t v).protocol (H.defaultRoute s)) d (C.outerStart s i d)
        (C.outerPost deferred s i d other) (C.outerErrors s)) →
    Checked (H.remaining s (H.defaultRoute s) i) d (C.outerStart s i d) (fun _ _ => True)
      (H.error s)

end BinaryJoltQed.Piop.Composition.Full.Spine.BigintParts
