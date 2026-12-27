import BinaryJoltQed.Piop.Chains.Defs.Layer

/-!
# Composition of steps on pairs of statements

A chain carries a pair of statements, one per stream. These lemmas compose `Hosted.Secure` steps
that act on one statement of the pair. The other statement's claim rides along as a side
condition on the oracle data. This is why `Layer.Sound` asks for security under every side
condition.

## Main statements

* `doneSecure`, `secureMapStmt`: the empty step, and a step with its output relabelled.
* `secureFrameFirst`, `secureFrameSecond`: a step on one statement of a pair.
* `secureSeqFirst`, `secureSeqSecond`: such a step followed by a step on the pair.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Chains

open scoped ENNReal
open Interactive Interaction OracleComp PFunctor CoreDefinitions Verifier.Transcript
  MvPolynomial
open BinaryJoltQed.Piop.Hosted

variable {O : OracleBundle} {X Y : Type}

/-! ### Composition with a side condition -/

section Composition

variable {X' Y' Z : Type} {p q : OracleProtocolSpec} [Choreo.HasUniformChallenges p]
  [Choreo.HasUniformChallenges q] {ok : Prop}

/-- **The step that outputs its input is secure**, with no error, for any language `L`. -/
theorem doneSecure (L : Set (X × O.Data)) :
    Secure ok (fun x : X => Choreo.done (Q := Unit) x (OracleMap.id O)) L L L (fun _ => 0) where
  complete _ := by
    rintro ⟨x, d⟩ w hx obs hobs
    simp only [Choreo.jointRun, Choreo.done, Choreo.jointRunAux_finish,
      Choreo.VerifierComp.eval_pure, List.all_nil, Bool.and_true, ite_true,
      mem_support_pure_iff] at hobs
    subst hobs
    exact ⟨rfl, hx⟩
  sound := RBRSoundnessTree.oracleVerifier_rbrSoundnessUsing _ _ _ _ _ fun ⟨x, d⟩ hx =>
    .done fun _ hacc => hx ((Choreo.oracleVerifier_validAcceptance_iff _ x d _ L).mp hacc).2

/-- **Mapping the output statement keeps a step secure.** Honest outputs must map to honest
outputs (`hHonest`). An output whose image is checked must itself be checked (`hChecked`). -/
theorem secureMapStmt {s : Step O X Y p} {g : Y → Z} {input : Set (X × O.Data)}
    {honest checked : Set (Y × O.Data)} {honest' checked' : Set (Z × O.Data)}
    {e : ChallengeNode oracleRoles p → ℝ≥0∞}
    (hHonest : ∀ y d, (y, d) ∈ honest → (g y, d) ∈ honest')
    (hChecked : ∀ y d, (g y, d) ∈ checked' → (y, d) ∈ checked)
    (hs : Secure ok s input honest checked e) :
    Secure ok (fun x => (s x).mapStmt g) input honest' checked' e where
  complete h := by
    intro x w hx obs hobs
    simp only [Choreo.jointRun, Choreo.jointRunAux_mapStmt, support_map, Set.mem_image] at hobs
    obtain ⟨o, ho, rfl⟩ := hobs
    obtain ⟨hSome, hOut⟩ := hs.complete h x w hx o ho
    exact ⟨by rw [hSome]; rfl, hHonest _ _ hOut⟩
  sound := by
    have hSound := hs.sound
    simp only [OracleVerifier.rbrSoundnessUsing_iff, Interactive.rbrSoundnessUsing] at hSound ⊢
    obtain ⟨state, bound⟩ := hSound
    refine ⟨{
      toFun := state.toFun
      emptyTranscript := state.emptyTranscript
      proverMove := state.proverMove
      fullTranscript := fun path hist x hFalse hAcc => ?_
    }, bound⟩
    apply state.fullTranscript path hist x hFalse
    have h := (Choreo.oracleVerifier_validAcceptance_iff (fun x => (s x).mapStmt g) x.1 x.2 _
      _).mp hAcc
    simp only [Choreo.eval_mapStmt] at h
    exact (Choreo.oracleVerifier_validAcceptance_iff s x.1 x.2 _ _).mpr ⟨h.1, hChecked _ _ h.2⟩

/-- **A step on the first statement is secure on pairs**, if it is secure under every side
condition. The side condition carries the claim of the second statement. -/
theorem secureFrameFirst {s : Step O X X' p} {L : Set (X × O.Data)}
    {L' : Set (X' × O.Data)} {M : Set (Y × O.Data)}
    {e : ChallengeNode oracleRoles p → ℝ≥0∞}
    (hs : ∀ extra : O.Data → Prop,
      Secure ok s (restrict L extra) (restrict L' extra) (restrict L' extra) e) :
    Secure ok (frameFirst (Y := Y) s) (pairLanguage L M) (pairLanguage L' M)
      (pairLanguage L' M) e :=
  Secure.specialize (s := fun x : X × Y => fun x₁ : X => (s x₁).mapStmt fun x' => (x', x.2))
    (mid := fun x => restrict L fun d => (x.2, d) ∈ M) Prod.fst (fun _ _ => Iff.rfl) fun x =>
      secureMapStmt (fun _ _ h => h) (fun _ _ h => h) (hs fun d => (x.2, d) ∈ M)

/-- **A step on the second statement is secure on pairs**, if it is secure under every side
condition. The side condition carries the claim of the first statement. -/
theorem secureFrameSecond {s : Step O Y Y' p} {L : Set (X × O.Data)}
    {M : Set (Y × O.Data)} {M' : Set (Y' × O.Data)}
    {e : ChallengeNode oracleRoles p → ℝ≥0∞}
    (hs : ∀ extra : O.Data → Prop,
      Secure ok s (restrict M extra) (restrict M' extra) (restrict M' extra) e) :
    Secure ok (frameSecond (X := X) s) (pairLanguage L M) (pairLanguage L M')
      (pairLanguage L M') e :=
  Secure.specialize (s := fun x : X × Y => fun y₁ : Y => (s y₁).mapStmt fun y' => (x.1, y'))
    (mid := fun x => restrict M fun d => (x.1, d) ∈ L) Prod.snd (fun _ _ => And.comm) fun x =>
      secureMapStmt (fun _ _ h => by exact ⟨h.2, h.1⟩) (fun _ _ h => by exact ⟨h.2, h.1⟩)
        (hs fun d => (x.1, d) ∈ L)

/-- **A step on the first statement, then a step on the pair.** The errors combine in
order. -/
theorem secureSeqFirst {s : Step O X X' p} {t : Step O (X' × Y) Z q}
    {L : Set (X × O.Data)} {L' : Set (X' × O.Data)} {M : Set (Y × O.Data)}
    {out : Set (Z × O.Data)} {e : ChallengeNode oracleRoles p → ℝ≥0∞}
    {f : ChallengeNode oracleRoles q → ℝ≥0∞}
    (hs : ∀ extra : O.Data → Prop,
      Secure ok s (restrict L extra) (restrict L' extra) (restrict L' extra) e)
    (ht : Secure ok t (pairLanguage L' M) out out f) :
    Secure ok (fun x : X × Y => (s x.1).bind fun x' => t (x', x.2)) (pairLanguage L M) out out
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles p (fun _ => q) e fun _ => f) :=
  Secure.specialize (s := fun x : X × Y => fun x₁ : X => (s x₁).bind fun x' => t (x', x.2))
    (mid := fun x => restrict L fun d => (x.2, d) ∈ M) Prod.fst (fun _ _ => Iff.rfl) fun x =>
      (hs fun d => (x.2, d) ∈ M).bind
        (Secure.specialize (s := fun _ : X' => t) (mid := fun _ => pairLanguage L' M)
          (fun x' => (x', x.2)) (fun _ _ => Iff.rfl) fun _ => ht)

/-- **A step on the second statement, then a step on the pair.** The errors combine in
order. -/
theorem secureSeqSecond {s : Step O Y Y' p} {t : Step O (X × Y') Z q}
    {L : Set (X × O.Data)} {M : Set (Y × O.Data)} {M' : Set (Y' × O.Data)}
    {out : Set (Z × O.Data)} {e : ChallengeNode oracleRoles p → ℝ≥0∞}
    {f : ChallengeNode oracleRoles q → ℝ≥0∞}
    (hs : ∀ extra : O.Data → Prop,
      Secure ok s (restrict M extra) (restrict M' extra) (restrict M' extra) e)
    (ht : Secure ok t (pairLanguage L M') out out f) :
    Secure ok (fun x : X × Y => (s x.2).bind fun y' => t (x.1, y')) (pairLanguage L M) out out
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles p (fun _ => q) e fun _ => f) :=
  Secure.specialize (s := fun x : X × Y => fun y₁ : Y => (s y₁).bind fun y' => t (x.1, y'))
    (mid := fun x => restrict M fun d => (x.1, d) ∈ L) Prod.snd (fun _ _ => And.comm) fun x =>
      (hs fun d => (x.1, d) ∈ L).bind
        (Secure.specialize (s := fun _ : Y' => t) (mid := fun _ => pairLanguage L M')
          (fun y' => (x.1, y')) (fun _ _ => And.comm) fun _ => ht)

end Composition

end BinaryJoltQed.Piop.Chains
