import BinaryJoltQed.Piop.Integer.Proofs.Stage.Transport
import BinaryJoltQed.Piop.Chains.Defs.Layer

/-!
# A step on a larger oracle bundle

A step can run on a larger bundle of oracles when it reads only part of them. The larger step
answers each oracle query through a map to the smaller bundle, and returns the larger bundle
unchanged. This is the route of `IntegerStage.openPartials`: `Choreo.mapBundle` followed by
`keepOracles` with the identity map.

The larger step keeps the security of the smaller one, with the same error. Its languages are
the pullbacks of the smaller ones along the map. A side condition on the larger data may ride
along, as the chain combinator asks (`Chains.restrict`), because the step leaves the data alone.

## Main definitions

* `widenStep`: run a step on a larger bundle through an oracle map.
* `pullLanguage`: a language on the smaller data, read on the larger data.

## Main statements

* `widenStep_eval`: the larger step evaluates the smaller one on the mapped data.
* `widenStep_complete`, `widenStep_sound`, `Secure.widen`: the larger step is secure.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Integer.StageProof

open scoped ENNReal
open Interactive Interaction OracleComp Choreo
open BinaryJoltQed.Piop.Hosted (Step Secure)
open BinaryJoltQed.Piop.Chains (restrict)

variable {O J : OracleBundle} {X Y : Type} {p : OracleProtocolSpec}

/-- **A step on a larger bundle.** The step `s` reads the oracles `O`. The larger step reads
the oracles `J` and answers each query of `s` through `route`. It returns the data of `J`
unchanged. Its messages, challenges and checks are those of `s`.

In Lean: `Choreo.mapBundle` answers the queries through `route`, and `keepOracles` with the
identity map returns the input bundle, as `IntegerStage.openPartials` does. -/
def widenStep (route : OracleMap J O) (s : Step O X Y p) : Step J X Y p :=
  fun x => keepOracles ((s x).mapBundle (c' := .base J) route) (OracleMap.id J)

/-- **A language read on the larger data.** A statement with data `d` of `J` lies in
`pullLanguage route L` when the statement with the mapped data `route.f d` lies in `L`. -/
def pullLanguage (route : OracleMap J O) (L : Set (X × O.Data)) : Set (X × J.Data) :=
  {z | (z.1, route.f z.2) ∈ L}

/-- **The larger step evaluates the smaller one on the mapped data.** Its checks and output
statement are those of `s` on `route.f d`, and its output data is `d` itself. -/
theorem widenStep_eval (route : OracleMap J O) (s : Step O X Y p) (x : X) (d : J.Data)
    (tr : OracleTranscript p) :
    (widenStep route s x).eval d tr =
      (((s x).eval (route.f d) tr).1, ((s x).eval (route.f d) tr).2.1, d) := by
  unfold widenStep
  rw [keep_eval, eval_mapBundle]
  rfl

/-- **The larger step is perfectly complete.** Let `s` be perfectly complete from `input` to
`honest`, and let every run of `s` return its input data (`Keeps`). Then the larger step is
perfectly complete between the pulled-back languages, with any side condition `extra` on the
larger data.

The premise `keeps` is needed because the larger step discards the output data of `s`. The
honest output of `s` must therefore hold on the input data. -/
theorem widenStep_complete (route : OracleMap J O) {s : Step O X Y p} (keeps : ∀ x, Keeps (s x))
    {input : Set (X × O.Data)} {honest : Set (Y × O.Data)} (extra : J.Data → Prop)
    (h : PerfectlyComplete s {z | z.1 ∈ input} {y | y.1 ∈ honest}) :
    PerfectlyComplete (widenStep route s) {z | z.1 ∈ restrict (pullLanguage route input) extra}
      {y | y.1 ∈ restrict (pullLanguage route honest) extra} := by
  rintro ⟨x, d⟩ w ⟨hin, hextra⟩ obs hobs
  unfold jointRun widenStep at hobs
  rw [keep_run, jointRunAux_mapBundle, _root_.support_map] at hobs
  obtain ⟨o, ho, rfl⟩ := hobs
  obtain ⟨verdict, out⟩ := h (x, route.f d) w hin o ho
  have hclaim := jointRunAux_claim_eq_evalClaim (s x) w (route.f d) true o ho
  have hdata : o.2.1.1.2 = route.f d := by
    rw [hclaim]
    exact keeps x _ _
  refine ⟨by simp [verdict], ?_, hextra⟩
  change (o.2.1.1.1, route.f d) ∈ honest
  rw [← hdata]
  exact out

/-- The tree with no bad events meets every error budget. -/
private theorem none_bounded : {p : OracleProtocolSpec} →
    (draw : QueryImpl (challengeSpec oracleRoles p) ProbComp) →
    (err : ChallengeNode oracleRoles p → ℝ≥0∞) → (BadEventTree.none p).Bounded draw err
  | .pure (), _, _ => trivial
  | .liftBind _ _, _, _ => by
    unfold BadEventTree.none
    split
    · exact fun _ => none_bounded _ _
    · refine ⟨?_, fun _ _ => none_bounded _ _⟩
      simp

/-- **The larger step is round-by-round sound with the same error.** Let `s` be round-by-round
sound from `input` to `checked` with the draw `draw` and the error `err`, and let every run of
`s` return its input data (`Keeps`). Then the larger step is round-by-round sound between the
pulled-back languages, with any side condition `extra` on the larger data.

A false input either fails `extra` or maps to a false input of `s`. In the first case no
transcript is accepted, since the output data is the input data. In the second case the bad
events of `s` serve. -/
theorem widenStep_sound (route : OracleMap J O) {s : Step O X Y p} (keeps : ∀ x, Keeps (s x))
    {input : Set (X × O.Data)} {checked : Set (Y × O.Data)} (extra : J.Data → Prop)
    {draw : QueryImpl (challengeSpec oracleRoles p) ProbComp}
    {err : ChallengeNode oracleRoles p → ℝ≥0∞}
    (h : (oracleVerifier s).rbrSoundnessUsing input checked draw err) :
    (oracleVerifier (widenStep route s)).rbrSoundnessUsing
      (restrict (pullLanguage route input) extra) (restrict (pullLanguage route checked) extra)
      draw err := by
  simp only [OracleVerifier.rbrSoundnessUsing_iff, Interactive.rbrSoundnessUsing] at h
  obtain ⟨state, bound⟩ := h
  have trees (z : X × J.Data) : ∃ bad : BadEventTree oracleRoles p,
      z ∉ restrict (pullLanguage route input) extra → bad.Bounded draw err ∧
        ∀ tr, (oracleVerifier (widenStep route s)).validAcceptance z tr
          (restrict (pullLanguage route checked) extra) → bad.Occurs tr := by
    by_cases inside : (z.1, route.f z.2) ∈ input
    · refine ⟨.none p, fun outside => ⟨none_bounded _ _, fun tr accepted => ?_⟩⟩
      rw [oracleVerifier_validAcceptance_iff, widenStep_eval] at accepted
      exact (outside ⟨inside, accepted.2.2⟩).elim
    · obtain ⟨bad, hbad⟩ := events p state (bound (z.1, route.f z.2) inside)
      have root : ¬ state.toFun (.root _) ⟨⟩ (z.1, route.f z.2) := fun hroot =>
        inside (state.emptyTranscript _ hroot)
      refine ⟨bad, fun _ => ⟨(hbad root).1, fun tr accepted => (hbad root).2 tr ?_⟩⟩
      rw [oracleVerifier_validAcceptance_iff, widenStep_eval] at accepted
      rw [oracleVerifier_validAcceptance_iff, keeps]
      exact ⟨accepted.1, accepted.2.1⟩
  choose bad hbad using trees
  exact OracleVerifier.rbrSoundnessUsing_of_badEvents _ _ _ _ _ bad (fun z hz => (hbad z hz).1)
    fun z hz => (hbad z hz).2

/-- **The larger step is secure with the same error.** Let `s` be secure from `input` to
`honest` and `checked` (`Hosted.Secure`), and let every run of `s` return its input data. Then
the larger step is secure between the pulled-back languages, with any side condition `extra`
on the larger data. This is the form `Chains.Layer.Sound` asks of every step. -/
theorem Secure.widen [HasUniformChallenges p] {ok : Prop} (route : OracleMap J O)
    {s : Step O X Y p} (keeps : ∀ x, Keeps (s x)) {input : Set (X × O.Data)}
    {honest checked : Set (Y × O.Data)} {err : ChallengeNode oracleRoles p → ℝ≥0∞}
    (h : Secure ok s input honest checked err) (extra : J.Data → Prop) :
    Secure ok (widenStep route s) (restrict (pullLanguage route input) extra)
      (restrict (pullLanguage route honest) extra) (restrict (pullLanguage route checked) extra)
      err where
  complete hok := widenStep_complete route keeps extra (h.complete hok)
  sound := widenStep_sound route keeps extra h.sound

end BinaryJoltQed.Piop.Integer.StageProof
