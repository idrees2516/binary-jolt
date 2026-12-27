import BinaryJoltQed.Piop.Hosted.Proofs.Composition
import BinaryJoltQed.Piop.Keccak.ArkLib.Statements

/-!
# Soundness of the steps of the Keccak GKR oracle reduction

A round-by-round soundness proof gives each prefix of the transcript a state: true when the
current claim is still true. A false input starts false. A prover message cannot make a false
state true. A challenge makes it true with probability at most the error at that node. At the
end a false state makes the verifier reject or output a false claim.

This file proves this for the building blocks of `keccakGkr` and composes them.

## Main results

* `sound_bind`, `sound_const`: composition when the second part reads the first output.
* `sumcheckRounds_sound`: the sum-check rounds, from a bound for one round.
* `drawChallenge_sound`, `sendValues_sound`: one challenge, one plain message.
-/

namespace BinaryJoltQed.Piop.Keccak

open Interactive Interaction OracleComp PFunctor FreeM Choreo
open scoped ENNReal

/-! ### Probabilities of uniform draws -/

section Probability

/-- A uniform draw from a finite type satisfies `P` with the share of elements that satisfy it.
Read `Pr{let x ← $ᵗ α}[P x]` as the probability that a uniform `x` satisfies `P`. -/
theorem prob_uniform {α : Type} [SampleableType α] [Fintype α] (P : α → Prop) :
    Pr{let x ← $ᵗ α}[P x] = uniformProb Finset.univ P := by
  classical
  rw [SampleableType.prEvent_uniformSample]
  unfold uniformProb
  rw [Finset.card_univ]

/-- A uniform draw from the elements of a finite set `space` satisfies `P` with the share of
the elements of `space` that satisfy it. The verifier draws the product point this way. -/
theorem prob_subtype {α : Type} (space : Finset α) [SampleableType space] (P : α → Prop) :
    Pr{let x ← $ᵗ space}[P x] = uniformProb space P := by
  classical
  have hcard : (Finset.univ.filter fun x : space => P x).card = (space.filter P).card := by
    rw [Finset.card_filter, Finset.card_filter]
    exact Finset.sum_coe_sort space fun x => if P x then 1 else 0
  rw [SampleableType.prEvent_uniformSample, hcard, Fintype.card_coe]
  unfold uniformProb
  congr

/-- An event that never holds has probability zero, below every bound. -/
theorem uniformProb_le_of_forall_not {α : Type} {space : Finset α} {P : α → Prop}
    (h : ∀ x, ¬ P x) (bound : ℝ≥0∞) : uniformProb space P ≤ bound := by
  classical
  have hempty : space.filter P = ∅ := Finset.filter_false_of_mem fun x _ => h x
  unfold uniformProb
  rw [hempty, Finset.card_empty, Nat.cast_zero, ENNReal.zero_div]
  exact bot_le

/-- `fieldShare F count` is `count / |F|`, as the round-by-round bounds state it. -/
theorem fieldShare_eq {F : Type} [Fintype F] (count : ℕ) :
    fieldShare F count = (count : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞) :=
  rfl

end Probability

/-! ### Constant errors -/

section Constant

/-- **A combination of constant errors is constant.** If both parts charge `c` at every challenge,
so does the appended protocol. -/
theorem combineDraw_eq_const (c : ℝ≥0∞) :
    (p₁ : OracleProtocolSpec) → (p₂ : Path p₁ → OracleProtocolSpec) →
    (ε₁ : ChallengeNode oracleRoles p₁ → ℝ≥0∞) →
    (ε₂ : (path : Path p₁) → ChallengeNode oracleRoles (p₂ path) → ℝ≥0∞) →
    (∀ x, ε₁ x = c) → (∀ path x, ε₂ path x = c) →
    ∀ x, combineDraw (m := fun _ => ℝ≥0∞) oracleRoles p₁ p₂ ε₁ ε₂ x = c
  | .pure _, _, _, _, _, h₂, x => h₂ ⟨⟩ x
  | .liftBind _ _, _, _, _, h₁, _, ⟨.inl x, h⟩ => h₁ ⟨.inl x, h⟩
  | .liftBind _ next, p₂, ε₁, ε₂, h₁, h₂, ⟨.inr ⟨b, x⟩, h⟩ =>
    combineDraw_eq_const c (next b) (fun path => p₂ ⟨b, path⟩)
      (fun x => ε₁ ⟨.inr ⟨b, x.val⟩, x.property⟩) (fun path => ε₂ ⟨b, path⟩)
      (fun x => h₁ ⟨.inr ⟨b, x.val⟩, x.property⟩) (fun path => h₂ ⟨b, path⟩) ⟨x, h⟩

/-- **A loop of constant errors is constant.** If every round and the tail charge `c` at every
challenge, so does the loop. -/
theorem repeatNodes_eq_const {p : ℕ → OracleProtocolSpec} (c : ℝ≥0∞) :
    (n : ℕ) → (q : OracleProtocolSpec) →
    (f : (i : Fin n) → ChallengeNode oracleRoles (p i) → ℝ≥0∞) →
    (g : ChallengeNode oracleRoles q → ℝ≥0∞) →
    (∀ i x, f i x = c) → (∀ x, g x = c) →
    ∀ x, repeatNodes (M := fun _ => ℝ≥0∞) n q f g x = c
  | 0, _, _, _, _, hg => hg
  | n + 1, q, f, g, hf, hg =>
      repeatNodes_eq_const c n _ (fun i => f i.castSucc) _ (fun i => hf i.castSucc)
        (combineDraw_eq_const c (p n) (fun _ => q) (f (Fin.last n)) (fun _ => g)
          (hf (Fin.last n)) fun _ => hg)

end Constant

/-! ### Reading an accepted transcript -/

section Accept

variable {In Out : OracleBundle} {StmtIn P Q StmtOut : Type} {p : OracleProtocolSpec}
  {s : StmtIn → Choreo .oracle (.base In) Out P Q StmtOut p} {stmt : StmtIn} {d : In.Data}
  {tr : OracleTranscript p} {L : Set (OracleVerifier.Output StmtOut Out)}

/-- An accepted transcript has every check of the script true. -/
theorem accepted_checks (h : (oracleVerifier s).validAcceptance (stmt, d) tr L) :
    ∀ chk ∈ ((s stmt).eval d tr).1, chk.holds = true :=
  ((oracleVerifier_validAcceptance_iff s stmt d tr L).mp h).1

/-- An accepted transcript has its output in the output language. -/
theorem accepted_mem (h : (oracleVerifier s).validAcceptance (stmt, d) tr L) :
    (((s stmt).eval d tr).2.1, ((s stmt).eval d tr).2.2) ∈ L :=
  ((oracleVerifier_validAcceptance_iff s stmt d tr L).mp h).2

end Accept

/-! ### Composition -/

section Compose

variable {O : OracleBundle} {A M T U : Type} {p₁ p₂ : OracleProtocolSpec}
  [HasUniformChallenges p₁] [HasUniformChallenges p₂]

/-- **A script on a fixed input.** Let `s` be sound from `relMid` to `relOut`. The script that
ignores its input and runs `s c` is sound from `relIn` if `c` is in `relMid` only on data where
every input is in `relIn`. -/
theorem sound_const {s : M → Choreo .oracle (.base O) O Unit Unit T p₁} (c : M)
    {relIn : Set (U × O.Data)} {relMid : Set (M × O.Data)} {relOut : Set (T × O.Data)}
    {e : ChallengeNode oracleRoles p₁ → ℝ≥0∞}
    (hc : ∀ u d, (c, d) ∈ relMid → (u, d) ∈ relIn)
    (hs : (oracleVerifier s).rbrSoundnessUsing relMid relOut ⟨uniformDraw p₁⟩ e) :
    (oracleVerifier fun _ : U => s c).rbrSoundnessUsing relIn relOut ⟨uniformDraw p₁⟩ e :=
  Hosted.specializeSound (s := fun _ => s) (mid := fun _ => relMid) (fun _ => c) hc fun _ => hs

/-- **Composition with parts that read the input.** On input `a` the script `t a` runs, then
the continuation `k a`. For each `a`, let `t a` be sound from the data that make `a` an input of
`relIn` to `relMid a`, and `k a` from `relMid a` to `relOut`. Then the composition is sound from
`relIn` to `relOut`, with the errors of the parts at their nodes. -/
theorem sound_bind {t : A → Choreo .oracle (.base O) O Unit Unit M p₁}
    {k : A → M → Choreo .oracle (.base O) O Unit Unit T p₂}
    {relIn : Set (A × O.Data)} {relMid : A → Set (M × O.Data)} {relOut : Set (T × O.Data)}
    {e₁ : ChallengeNode oracleRoles p₁ → ℝ≥0∞} {e₂ : ChallengeNode oracleRoles p₂ → ℝ≥0∞}
    (h₁ : ∀ a, (oracleVerifier fun _ : Unit => t a).rbrSoundnessUsing
      {x | (a, x.2) ∈ relIn} (relMid a) ⟨uniformDraw p₁⟩ e₁)
    (h₂ : ∀ a, (oracleVerifier (k a)).rbrSoundnessUsing (relMid a) relOut ⟨uniformDraw p₂⟩ e₂) :
    (oracleVerifier fun a => (t a).bind (k a)).rbrSoundnessUsing relIn relOut
      ⟨uniformDraw (p₁.append fun _ => p₂)⟩
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles p₁ (fun _ => p₂) e₁ fun _ => e₂) := by
  refine Hosted.specializeSound (s := fun a (_ : Unit) => (t a).bind (k a))
    (mid := fun a => {x | (a, x.2) ∈ relIn}) (fun _ => ()) (fun _ _ h => h) fun a => ?_
  rw [uniformDraw_append]
  exact rbrSoundnessUsing_bind (fun _ : Unit => t a) (k a) (h₁ a) (h₂ a)

end Compose

/-! ### Sum-check rounds -/

section Rounds

variable {F : Type} [Field F] [Fintype F] [SampleableType F] {B : OracleBundle} {M : Type}
  {n : ℕ} (step : Fin n → M → F → F → F) (honest : B.Data → Fin n → (Fin n → F) → M)
  (Holds : ℕ → (Fin n → F) → F → B.Data → Prop) (err : ℝ≥0∞)

omit [Field F] in
/-- **One sum-check round.** The state is `Holds i point value` on the tables. A round makes a
false state true with probability at most `err`, for every coefficient message. -/
theorem sumcheckRound_sound (i : Fin n)
    (hround : ∀ (r : Fin n → F) (v : F) (d : B.Data), ¬ Holds i r v d → ∀ c : M,
      uniformProb Finset.univ
        (fun x => Holds (i.val + 1) (Function.update r i x) (step i c x v) d) ≤ err) :
    (oracleVerifier (sumcheckRound B step honest i)).rbrSoundnessUsing
      {x | Holds i x.1.1 x.1.2 x.2} {x | Holds (i.val + 1) x.1.1 x.1.2 x.2}
      ⟨uniformDraw (roundProtocolSpec M F)⟩ (fun _ => err) :=
  RBRSoundnessTree.oracleVerifier_rbrSoundnessUsing _ _ _ _ _ fun ⟨⟨r, v⟩, d⟩ hx =>
    .messageKeep fun c => .oracleChallenge
      (fun x => Holds (i.val + 1) (Function.update r i x) (step i c x v) d)
      (fun _ => (prob_uniform _).trans_le (hround r v d hx c))
      fun _ => .done fun bad acc => bad (accepted_mem acc)

/-- **The `n` sum-check rounds.** Let `Holds i point value` be the claim after `i` rounds. If
each round makes a false claim true with probability at most `err`, the rounds are sound from
`Holds 0` at the zero point to `Holds n` at the output point and value. -/
theorem sumcheckRounds_sound
    (hround : ∀ (i : Fin n) (r : Fin n → F) (v : F) (d : B.Data), ¬ Holds i r v d →
      ∀ c : M, uniformProb Finset.univ
        (fun x => Holds (i.val + 1) (Function.update r i x) (step i c x v) d) ≤ err) :
    (oracleVerifier (sumcheckRounds B n step honest)).rbrSoundnessUsing
      {x | Holds 0 0 x.1 x.2} {x | Holds n x.1.1 x.1.2 x.2}
      ⟨uniformDraw (roundsProtocolSpec M F n)⟩ (fun _ => err) := by
  rw [← funext (repeatNodes_eq_const (p := fun _ => roundProtocolSpec M F) err n
    OracleProtocolSpec.done (fun _ _ => err) (fun _ => err) (fun _ _ => rfl) fun _ => rfl)]
  refine Hosted.specializeSound (f := fun start => ((0 : Fin n → F), start))
    (mid := fun _ => {x | Holds 0 x.1.1 x.1.2 x.2}) (fun _ _ h => h) fun _ => ?_
  exact rbrSoundness_repeatUp (T := fun _ => (Fin n → F) × F) (B := fun _ => B)
    (W := fun _ => Unit) (p := fun _ => roundProtocolSpec M F) n _ _
    (fun i => {x : ((Fin n → F) × F) × B.Data | Holds i x.1.1 x.1.2 x.2}) _
    (fun i => sumcheckRound_sound step honest Holds err i (hround i))
    (RBRSoundnessTree.oracleVerifier_rbrSoundnessUsing _ _ _ _ _ fun ⟨_, _⟩ hx =>
      .done fun _ acc => hx (accepted_mem acc))

end Rounds

/-! ### Challenges and plain messages -/

section Moves

variable {F : Type} [Field F] {B : OracleBundle} {S : Type}

/-- **One challenge.** Let `Pin` be the input claim on the tables and `Post c` the claim after
the challenge `c`. If `Pin` is false, `Post c` holds for at most an `err` share of challenges. -/
theorem drawChallenge_sound {C : Type} [SampleableType C] [Fintype C] (Pin : B.Data → Prop)
    (Post : C → B.Data → Prop) (err : ℝ≥0∞)
    (h : ∀ d, ¬ Pin d → uniformProb Finset.univ (fun c => Post c d) ≤ err) :
    (oracleVerifier (drawChallenge (S := S) B C)).rbrSoundnessUsing {x | Pin x.2}
      {x | Post x.1 x.2} ⟨uniformDraw (drawProtocolSpec C)⟩ (fun _ => err) :=
  RBRSoundnessTree.oracleVerifier_rbrSoundnessUsing _ _ _ _ _ fun ⟨_, d⟩ hx =>
    .oracleChallenge (fun c => Post c d) (fun _ => (prob_uniform _).trans_le (h d hx))
      fun _ => .done fun bad acc => bad (accepted_mem acc)

omit [Field F] in
/-- **One plain message.** A message has no challenge, so it is sound when every output claim
`Post v` gives the input claim `Pin`. -/
theorem sendValues_sound (count : ℕ) (honest : B.Data → Fin count → F) (Pin : B.Data → Prop)
    (Post : (Fin count → F) → B.Data → Prop) (h : ∀ v d, Post v d → Pin d)
    (e : ChallengeNode oracleRoles (valuesProtocolSpec F count) → ℝ≥0∞) :
    (oracleVerifier (sendValues (S := S) B F count honest)).rbrSoundnessUsing {x | Pin x.2}
      {x | Post x.1 x.2} ⟨uniformDraw (valuesProtocolSpec F count)⟩ e := by
  cases count with
  | zero =>
    exact RBRSoundnessTree.oracleVerifier_rbrSoundnessUsing _ _ _ _ _ fun ⟨_, _⟩ hx =>
      .done fun _ acc => hx (h _ _ (accepted_mem acc))
  | succ count =>
    exact RBRSoundnessTree.oracleVerifier_rbrSoundnessUsing _ _ _ _ _ fun ⟨_, _⟩ hx =>
      .messageKeep fun _ => .done fun _ acc => hx (h _ _ (accepted_mem acc))

end Moves

end BinaryJoltQed.Piop.Keccak
