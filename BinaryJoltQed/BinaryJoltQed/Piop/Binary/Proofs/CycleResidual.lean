import BinaryJoltQed.Piop.Binary.Defs.Component
import BinaryJoltQed.Piop.Binary.Proofs.Certificate
import BinaryJoltQed.Piop.Router.Cycles.Proofs.Configured
import BinaryJoltQed.Piop.Router.Slots.Proofs.GatherSoundness

/-!
# Carrying the binary mirror certificate through the cycle join

The record reduction checks the mirror certificate at the cycle point $r_3$ (`Certified`). The
cycle join draws $r_3$, one coordinate per round. This file shows that the join's own rounds
already pay for the certificate. No extra error term is needed.

If the digits do not decode, one nonzero polynomial in the
cycle point vanishes wherever the certificate holds (`exists_certificateResidual`). It has degree
at most two in each coordinate, and the join's rounds have degree five. So the join carries it
like any other deferred residual (`configured_carries_polynomial_residuals`), at the join's own
error `configuredRoundError`.

## Main definitions

* `DigitPointer.certificateResidual`: one failing digit's mirror residual, or zero when the
  digits decode.

## Main statements

* `rbrSoundness_of_subset`: round-by-round soundness survives a larger input language and a
  smaller output language.
* `DigitPointer.decodes_of_encodes`: digits that encode the pointers decode.
* `configured_certifies_pointer`: the configured cycle join is round-by-round sound from decoding
  digits to the certificate at its own $r_3$, at the error `configuredRoundError`.
* `BinaryHost.CycleJoin.checked_certified`: router steps that run the configured cycle join
  certify the digits at the component's $r_3$, at the join's own error.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open scoped ENNReal
open Interactive MvPolynomial Verifier.Transcript Router.Cycles

variable {O : OracleBundle} {logT : ℕ}

/-- **Round-by-round soundness under a change of languages.** A verifier that is sound from `L`
to `M` is also sound from any larger input language `L'` to any smaller output language `M'`.

How to read it: a false input of `L'` is a false input of `L`. An accepting run into `M'` is an
accepting run into `M`. The errors do not change. -/
theorem rbrSoundness_of_subset {p : OracleProtocolSpec} {A B : OracleBundle} {X Y : Type}
    [∀ c, SampleableType (challengeSpec oracleRoles p c)]
    {V : OracleVerifier p X Y A B} {L L' : Set (X × A.Data)} {M M' : Set (Y × B.Data)}
    {err : ChallengeNode oracleRoles p → ℝ≥0∞}
    (sound : V.rbrSoundness L M err) (hL : L ⊆ L') (hM : M' ⊆ M) :
    V.rbrSoundness L' M' err :=
  sound_of_pointwise fun x hx => soundAt_of_verifier sound x (fun h => hx (hL h))
    fun _ ⟨out, h, hm⟩ => ⟨out, h, hM hm⟩

namespace DigitPointer

variable (pointer : DigitPointer O logT)

open Classical in
/-- **The certificate residual of the committed data.** It is the nonzero polynomial of
`exists_certificateResidual` when the digits do not decode. Otherwise it is zero.

How to read it: a polynomial in the $\log T$ cycle coordinates, fixed by the data alone. The
cycle join's rounds bind it at $r_3$.
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::MirrorCertificate::residual` -/
def certificateResidual (data : O.Data) (logRecords live : ℕ) : MvPolynomial (Fin logT) F128 :=
  if h : pointer.Decodes data logRecords live then 0
  else Classical.choose (pointer.exists_certificateResidual data logRecords live h)

/-- **The certificate residual has degree at most two in each cycle coordinate.** -/
theorem degreeOf_certificateResidual_le (data : O.Data) (logRecords live : ℕ) (i : Fin logT) :
    (pointer.certificateResidual data logRecords live).degreeOf i ≤ 2 := by
  unfold certificateResidual
  split_ifs with h
  · simp
  · exact (Classical.choose_spec
      (pointer.exists_certificateResidual data logRecords live h)).1 i

/-- **A zero residual means decoding digits.** -/
theorem decodes_of_certificateResidual_eq_zero (data : O.Data) (logRecords live : ℕ)
    (hZero : pointer.certificateResidual data logRecords live = 0) :
    pointer.Decodes data logRecords live := by
  by_contra hUndecoded
  simp only [certificateResidual, hUndecoded, ↓reduceDIte] at hZero
  exact (Classical.choose_spec
    (pointer.exists_certificateResidual data logRecords live hUndecoded)).2.1 hZero

/-- **The residual vanishes wherever the certificate holds.** -/
theorem eval_certificateResidual_of_certified (data : O.Data) (logRecords live : ℕ)
    (point : Fin logT → F128) (hCertified : pointer.Certified data point logRecords live) :
    eval point (pointer.certificateResidual data logRecords live) = 0 := by
  unfold certificateResidual
  split_ifs with h
  · simp
  · exact (Classical.choose_spec
      (pointer.exists_certificateResidual data logRecords live h)).2.2 point hCertified

/-- **Encoded pointers decode.** Digits that encode some cycles, with cycle zero on every dead
record, satisfy `Decodes`.

How to read it: the binary component's join state holds `Encodes` of the view's pointers and
their dead-record clause. `Decodes` asks only for some such cycles, so the view's pointers are
a witness. This turns the component's state into the input language of
`configured_certifies_pointer`. -/
theorem decodes_of_encodes {data : O.Data} {logRecords live : ℕ} {cycle : ℕ → ℕ}
    (hEncodes : pointer.Encodes data logRecords cycle)
    (hDead : ∀ record, live ≤ record → cycle record = 0) :
    pointer.Decodes data logRecords live :=
  ⟨cycle, hEncodes, hDead⟩

end DigitPointer

section Join

variable {admitted : Verifier.Admitted} {oracles : ConfiguredOracles admitted} {Stmt : Type}
  {phase : Option LinkPhase}

/-- A cycle residual seen as a join residual has no link variable. -/
private theorem link_degree (p : MvPolynomial (Fin admitted.logT) F128)
    (j : Fin (linkDrawCount phase)) :
    (rename (Sum.inr : Fin admitted.logT → Fin (linkDrawCount phase) ⊕ Fin admitted.logT)
      p).degreeOf (.inl j) = 0 := by
  by_contra h
  obtain ⟨_, _, he⟩ := mem_vars_rename _ _ (mem_vars_iff_degreeOf_ne_zero.mpr h)
  cases he

/-- Fixing the link draws leaves a cycle residual unchanged. -/
private theorem restrict_rename (p : MvPolynomial (Fin admitted.logT) F128)
    (links : LinkData phase) :
    restrictLinks (rename (Sum.inr : Fin admitted.logT → Fin (linkDrawCount phase) ⊕
      Fin admitted.logT) p) links = p := by
  rw [restrictLinks, bind₁_rename]
  change bind₁ X p = p
  rw [bind₁_X_left, AlgHom.id_apply]

/-- **The cycle join carries the binary mirror certificate at no extra cost.** The configured
cycle join is round-by-round sound from decoding digits to the certificate at its own $r_3$. Its
error is `configuredRoundError`, the error of the join without the certificate.

How to read it. The input language adds two facts to the join's own claims: the carried claim
`carried` and decoding digits. The output language keeps `carried` and adds the certificate at
the output's cycle point. So if the digits
do not decode, an accepting run that certifies them needs a bad round challenge.

Why each premise is there.
* `agree`, `contract`, `linkSound`: the join's own soundness, as in
  `configured_round_by_round_sound`.

The residual has degree at most two in each cycle coordinate, and the rounds have degree five.
It has no link variable, so the link draws pay nothing for it.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles`,
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::MirrorCertificate::residual` -/
theorem configured_certifies_pointer (native : NativeConfiguration admitted oracles Stmt phase)
    (hosted : Option native.batch.Hosted) (linkError : ℝ≥0∞)
    (pointer : DigitPointer oracles.bundle admitted.logT) (logRecords live : ℕ)
    (carried : (Fin 17 → F128) → oracles.bundle.Data → Prop)
    (agree : (native.batch.withHosted admitted hosted).TerminalAgrees)
    (contract : native.OutputContract)
    (linkSound : LinkPhaseSound linkError phase native hosted) :
    (Choreo.oracleVerifier (configuredProtocol admitted phase native hosted)).rbrSoundness
      {claim | claim ∈ configuredInputLanguage phase native hosted ∧
        carried (native.view claim.1).slotPoint claim.2 ∧ pointer.Decodes claim.2 logRecords live}
      {claim | claim ∈ configuredOutputLanguage native hosted ∧
        carried (configuredSlotPoint native hosted claim.1) claim.2 ∧
        pointer.Certified claim.2 (configuredCyclePoint native hosted claim.1)
          logRecords live}
      (configuredRoundError admitted.logT linkError phase
        (native.batch.withHosted admitted hosted).count
        (native.batch.withHosted admitted hosted).Opening) := by
  let residual : Unit → (Fin 17 → F128) → oracles.bundle.Data →
      ConfiguredResidual phase admitted.logT := fun _ _ data =>
    rename Sum.inr (pointer.certificateResidual data logRecords live)
  have sound := configured_carries_polynomial_residuals admitted oracles Stmt phase native hosted
    linkError residual carried
    agree contract linkSound
    (fun _ _ data i => by
      simp only [residual]
      rw [degreeOf_rename_of_injective Sum.inr_injective]
      exact pointer.degreeOf_certificateResidual_le data logRecords live i)
    (fun _ _ data => by simp [residual, link_degree])
  refine rbrSoundness_of_subset sound ?_ ?_
  · rintro claim ⟨hIn, hCarried, hZero⟩
    refine ⟨hIn, hCarried, pointer.decodes_of_certificateResidual_eq_zero _ _ _ ?_⟩
    exact (rename_eq_zero_iff_of_injective _ Sum.inr_injective).mp (hZero ())
  · rintro claim ⟨hOut, hCarried, hCertified⟩
    refine ⟨hOut, hCarried, fun _ => ?_⟩
    simp only [residual, restrict_rename]
    exact pointer.eval_certificateResidual_of_certified _ _ _ _ hCertified

end Join

section Host

open Router.Slots (Checked Errors)

/-- **The router steps' errors**: the step before the join, the join's `configuredRoundError`
with link error `linkError`, then the step after the join. -/
def CycleStage.joinErrors (stage : CycleStage O) (linkError : ℝ≥0∞)
    {preSpec afterSpec : OracleProtocolSpec} (preErr : Errors preSpec)
    (afterErr : Errors afterSpec) :
    Errors (stage.joinSpec preSpec afterSpec) :=
  combineDraw (m := fun _ => ℝ≥0∞) oracleRoles _ _ preErr fun _ =>
    combineDraw (m := fun _ => ℝ≥0∞) oracleRoles _ _
      (configuredRoundError stage.admitted.logT linkError stage.phase stage.batch.count
        stage.batch.Opening) fun _ => afterErr

/-- A soundness tree from a true state: no step has anything to bound. -/
private def trustedTree {state : Prop} (h : state) :
    {p : OracleProtocolSpec} → {accept : OracleTranscript p → Prop} →
    {draw : QueryImpl (challengeSpec oracleRoles p) ProbComp} → {err : Errors p} →
    RBRSoundnessTree oracleRoles p state accept draw err
  | .pure _, _, _, _ => .done fun hn => absurd h hn
  | .liftBind (.message _) _, _, _, _ => .messageKeep fun _ => trustedTree h
  | .liftBind (.oracle _ _) _, _, _, _ =>
    .proverMove rfl (fun _ => state) (fun hn => absurd h hn) fun _ => trustedTree h
  | .liftBind (.challenge _) _, _, _, _ =>
    .challenge rfl (fun _ => state) (fun hn => absurd h hn) fun _ => trustedTree h

/-- **A true state needs no certificate.** The certificate bounds runs only when the state is
false, so a true state gives one for every output test and every error. -/
theorem checked_of_true {O M : OracleBundle} {A : Type} {p : OracleProtocolSpec}
    [Choreo.HasUniformChallenges p] {s : Choreo .oracle (.base O) M Unit Unit A p} {d : O.Data}
    {state : Prop} {post : A → M.Data → Prop} {err : Errors p} (h : state) :
    Checked s d state post err :=
  ⟨trustedTree h⟩

/-- Moving digits to an equal trace exponent keeps `Decodes`. -/
theorem DigitPointer.decodes_rec {n m : ℕ} (h : n = m) (p : DigitPointer O n) (data : O.Data)
    (logRecords live : ℕ) :
    (h ▸ p).Decodes data logRecords live ↔ p.Decodes data logRecords live := by
  subst h; rfl

/-- Moving digits to an equal trace exponent moves the certificate's point back. -/
theorem DigitPointer.certified_rec {n m : ℕ} (h : n = m) (p : DigitPointer O n) (data : O.Data)
    (point : Fin m → F128) (logRecords live : ℕ) :
    (h ▸ p).Certified data point logRecords live ↔
      p.Certified data (fun i => point (Fin.cast h i)) logRecords live := by
  subst h; rfl

/-- **Router steps that run the cycle join certify the digits.** If the digits do not decode,
the router steps accept with true join outputs and the certificate at the component's $r_3$
only after a bad draw. The error is the join's own (`CycleStage.joinErrors`), at any errors of
the steps around it.

How to read it: `link` says that the host's router steps are a step before the join, the
configured cycle join, then a step after it (`BinaryHost.CycleJoin`). The output keeps the
join's output claims (`OutputHolds`), which later stages check.

Why each premise is there.
* `agree`, `contract`, `linkSound`: the join's own soundness, as in
  `configured_certifies_pointer`.
* `link`: the host's join is that join, and the component's $r_3$ is the join's.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles`,
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::MirrorCertificate::residual` -/
theorem BinaryHost.CycleJoin.checked_certified {view : BinaryView O} {drawCount : ℕ}
    {outerSpec preSpec afterSpec bytecodeSpec : OracleProtocolSpec}
    [Choreo.HasUniformChallenges preSpec] [Choreo.HasUniformChallenges afterSpec]
    {stage : CycleStage O}
    {host : BinaryHost view drawCount outerSpec (stage.joinSpec preSpec afterSpec) bytecodeSpec}
    (link : host.CycleJoin stage) (linkError : ℝ≥0∞)
    (agree : stage.batch.TerminalAgrees) (contract : stage.native.OutputContract)
    (linkSound : LinkPhaseSound linkError stage.phase stage.native stage.hosted)
    (digits : DigitPointer O view.logT) (data : O.Data) (y : host.Outer)
    (sigma : Fin view.logRecords → F128) (lambdas : Fin 5 → F128)
    (preErr : Errors preSpec) (afterErr : Errors afterSpec) :
    Checked (host.join y sigma lambdas) data (digits.Decodes data view.logRecords view.live)
      (fun z out => stage.OutputHolds (link.cycleOutput z) out ∧
        digits.Certified out (host.cyclePoint z) view.logRecords view.live)
      (stage.joinErrors linkError preErr afterErr) := by
  by_cases hDecodes : digits.Decodes data view.logRecords view.live
  · exact checked_of_true hDecodes
  let pointer : DigitPointer O stage.admitted.logT := link.logT_eq.symm ▸ digits
  rw [link.join_eq]
  refine Checked.bind (mid := fun u d => stage.InputHolds (link.statement u) d ∧
      pointer.Decodes d view.logRecords view.live) (Checked.impossible fun tr hm => hDecodes ?_)
    fun u d => ?_
  · rw [link.pre_keeps] at hm
    exact (DigitPointer.decodes_rec _ digits _ _ _).mp hm.2
  refine Checked.bind (mid := fun out d => stage.OutputHolds out d ∧
      pointer.Certified d (stage.cyclePoint out) view.logRecords view.live) ?_ fun out d => ?_
  · have sound := configured_certifies_pointer stage.native stage.hosted linkError pointer
      view.logRecords view.live (fun _ _ => True) agree contract linkSound
    rw [Choreo.rbrSoundness_iff_uniformDraw] at sound
    exact Checked.of_sound (s := stage.join) sound (fun hm => ⟨hm.1, hm.2.2⟩)
      fun _ hp => ⟨hp.1, trivial, hp.2⟩
  by_cases hm : stage.OutputHolds out d ∧
      pointer.Certified d (stage.cyclePoint out) view.logRecords view.live
  · exact checked_of_true hm
  refine Checked.impossible fun tr hp => hm ?_
  have hOut := link.after_output u out d tr
  have hPoint := funext (link.cyclePoint_eq ((link.after u out).eval d tr).2.1)
  rw [hOut] at hPoint
  rw [hPoint, link.after_keeps, hOut] at hp
  exact ⟨hp.1, (DigitPointer.certified_rec _ digits _ _ _ _).mpr hp.2⟩

end Host

end BinaryJoltQed.Piop.Binary
