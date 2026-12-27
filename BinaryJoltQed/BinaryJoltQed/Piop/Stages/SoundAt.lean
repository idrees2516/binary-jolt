import ArkLib.Interactive.Choreo.Draw
import ArkLib.Interactive.Choreo.Lift
import ArkLib.Interactive.Security.Composition.RoundByRoundSoundness
import ArkLib.Interactive.Security.RoundByRound.Tree

/-!
# Soundness at one input

A claim reduction is round-by-round sound when, from false input claims, every accepting run
with true output claims passes through a challenge that turned the claims true, and each such
challenge has small probability. A block of stages reads its claims by name from the scope, so a
later line may read the block's input as well as an earlier line's output. ArkLib's composition
theorems for round-by-round soundness do not allow that. Soundness is therefore proved for one
run at a time: at one input and one committed table, a round-by-round soundness tree for the run,
whose leaves ask that every check of the verifier pass and that the output claims hold.

## Main definitions

* `SoundAt`: soundness at one input, a round-by-round soundness tree for one run.

## Main statements

* `SoundAt.of_sound`, `SoundAt.sound`: ArkLib's round-by-round soundness gives soundness at every
  input, and soundness at every input gives it back.
* `SoundAt.bind_of_accepts`: soundness at one input along a script followed by the rest, at the
  combined error, where the rest needs to be sound only after a run of the first part that passes
  every check.
* `SoundAt.of_holds`, `SoundAt.impossible`, `SoundAt.weaken`, `SoundAt.and`: a true state, an
  output that never holds, a weaker state or a stronger output test, and two trees of one script.
* `SoundAt.draw`, `SoundAt.message`: a challenge charges its error at the root; a message cannot
  turn false claims true.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp PFunctor FreeM Interaction.TwoParty.Lens
open scoped ENNReal

namespace SoundAt

/-- A bounded state function gives a tree rooted at its empty-transcript state. -/
private def treeOf {A : Type} (a : A) :
    {p : OracleProtocolSpec} → {L : Set A} → {accept : A → OracleTranscript p → Prop} →
    {draw : QueryImpl (challengeSpec oracleRoles p) ProbComp} →
    {err : ChallengeNode oracleRoles p → ℝ≥0∞} →
    (F : StateFunction oracleRoles p A L accept) → F.BoundedAt draw err a →
    RBRSoundnessTree oracleRoles p (F.toFun (.root _) () a) (accept a) draw err
  | .pure _, _, _, _, _, F, _ => .done (F.fullTranscript (.root _) () a)
  | .liftBind pos next, _, _, draw, _, F, bound => by
    let step := fun x => (F.child x).toFun (.root _) () a
    cases h : owner oracleRoles pos with
    | sender =>
      exact .proverMove h step (F.proverMove (.root _) () a h)
        fun x => treeOf a (F.child x) (bound.child x)
    | receiver =>
      refine .challenge h step (fun hn => ?_) fun x => treeOf a (F.child x) (bound.child x)
      have cost := bound pos next (.root _) h ()
      have sample : sampleAt oracleRoles draw (.root _) h = rootDraw oracleRoles pos next draw h :=
        LawfulFunctor.id_map _
      rw [sample] at cost
      exact (prEvent_mono _ _ _ fun _ hx => ⟨hn, hx⟩).trans cost

/-- Graft a tree for the continuation onto each leaf of a tree. -/
private def graft {q : OracleProtocolSpec} (dq : Choreo.Draw q)
    (eq : ChallengeNode oracleRoles q → ℝ≥0∞) :
    {p : OracleProtocolSpec} → {state : Prop} → {accept : OracleTranscript p → Prop} →
    {draw : QueryImpl (challengeSpec oracleRoles p) ProbComp} →
    {err : ChallengeNode oracleRoles p → ℝ≥0∞} →
    RBRSoundnessTree oracleRoles p state accept draw err →
    (result : OracleTranscript (FreeM.append p fun _ => q) → Prop) →
    (∀ tr, RBRSoundnessTree oracleRoles q (accept tr)
      (fun tail => result (Generic.Transcript.append p (fun _ => q) tr tail)) ⟨dq⟩ eq) →
    RBRSoundnessTree oracleRoles (FreeM.append p fun _ => q) state result
      ⟨combineDraw oracleRoles p (fun _ => q) draw fun _ => dq⟩
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles p (fun _ => q) err fun _ => eq)
  | _, _, _, _, _, .done closing, _, next =>
      (next ⟨⟩).weaken closing (fun _ h => h)
  | _, _, _, _, _, .proverMove hs fresh step sub, result, next =>
      .proverMove hs fresh step fun x =>
        graft dq eq (sub x) (fun tr => result ⟨x, tr⟩) (fun tr => next ⟨x, tr⟩)
  | _, _, _, _, _, .challenge hr fresh bound sub, result, next =>
      .challenge hr fresh bound fun x =>
        graft dq eq (sub x) (fun tr => result ⟨x, tr⟩) (fun tr => next ⟨x, tr⟩)

/-- A tree in which no transcript is accepted, at any state and error. -/
private def rejected : {p : OracleProtocolSpec} → {state : Prop} →
    {accept : OracleTranscript p → Prop} →
    {draw : QueryImpl (challengeSpec oracleRoles p) ProbComp} →
    {err : ChallengeNode oracleRoles p → ℝ≥0∞} →
    (∀ tr, ¬ accept tr) → RBRSoundnessTree oracleRoles p state accept draw err
  | .pure _, _, _, _, _, h => .done fun _ => h _
  | .liftBind (.message _) _, _, _, _, _, h => .messageKeep fun x => rejected fun tr => h ⟨x, tr⟩
  | .liftBind (.oracle _ _) _, _, _, _, _, h =>
    .proverMove rfl (fun _ => False) (fun _ _ => id) fun x => rejected fun tr => h ⟨x, tr⟩
  | .liftBind (.challenge _) _, _, _, _, _, h =>
    .challenge rfl (fun _ => False) (by intro; simp) fun x => rejected fun tr => h ⟨x, tr⟩

/-- A tree whose every state is true. Each bound has a false state as its premise, so it is
vacuous here. -/
private def trueTree : {p : OracleProtocolSpec} → {accept : OracleTranscript p → Prop} →
    {draw : QueryImpl (challengeSpec oracleRoles p) ProbComp} →
    {err : ChallengeNode oracleRoles p → ℝ≥0∞} →
    RBRSoundnessTree oracleRoles p True accept draw err
  | .pure _, _, _, _ => .done fun h => (h trivial).elim
  | .liftBind (.message _) _, _, _, _ => .messageKeep fun _ => trueTree
  | .liftBind (.oracle _ _) _, _, _, _ =>
    .proverMove rfl (fun _ => True) (fun h => (h trivial).elim) fun _ => trueTree
  | .liftBind (.challenge _) _, _, _, _ =>
    .challenge rfl (fun _ => True) (fun h => (h trivial).elim) fun _ => trueTree

end SoundAt

variable {O M N : OracleBundle} {A B : Type} {p q : OracleProtocolSpec}
    [Choreo.HasUniformChallenges p] [Choreo.HasUniformChallenges q]

/-- **Soundness at one input.** `SoundAt s d state post err` says that there is an ArkLib
round-by-round soundness tree for the run of `s` on the committed data `d`, rooted at the truth
value `state` of the input claims. Its leaves ask that every check pass and that `post` hold of
the output claims and data. While the state is false, the challenge at node `c` makes it true
with probability at most `err c`. -/
def SoundAt (s : Choreo .oracle (.base O) M Unit Unit A p) (d : O.Data) (state : Prop)
    (post : A → M.Data → Prop) (err : ChallengeNode oracleRoles p → ℝ≥0∞) : Prop :=
  Nonempty (RBRSoundnessTree oracleRoles p state
    (fun tr => (∀ chk ∈ (s.eval d tr).1, chk.holds = true) ∧
      post (s.eval d tr).2.1 (s.eval d tr).2.2) ⟨Choreo.uniformDraw p⟩ err)

/-- **Soundness at one input from round-by-round soundness.** A script that is round-by-round
sound from `L` to `R` is sound at the input `a` and table `d`, from any state that `(a, d) ∈ L`
implies, to any output test that implies membership in `R` on that run. -/
theorem SoundAt.of_sound {s : Choreo.OracleScript A O B M p Unit Unit}
    {L : Set (A × O.Data)} {R : Set (B × M.Data)} {err : ChallengeNode oracleRoles p → ℝ≥0∞}
    (sound : (Choreo.oracleVerifier s).rbrSoundnessUsing L R ⟨Choreo.uniformDraw p⟩ err)
    {a : A} {d : O.Data} {state : Prop} {post : B → M.Data → Prop}
    (start : (a, d) ∈ L → state)
    (finish : ∀ tr, post ((s a).eval d tr).2.1 ((s a).eval d tr).2.2 →
      ((s a).eval d tr).2 ∈ R) :
    SoundAt (s a) d state post err := by
  rw [OracleVerifier.rbrSoundnessUsing_iff] at sound
  obtain ⟨F, bound⟩ := sound
  have tree := SoundAt.treeOf (a, d) F.extendToLanguage
    (StateFunction.BoundedAt.extendToLanguage bound (a, d))
  refine ⟨tree.weaken (fun hn h => hn (start (F.extendToLanguage.emptyTranscript _ h))) ?_⟩
  exact fun tr h => (Choreo.oracleVerifier_validAcceptance_iff s a d tr R).mpr
    ⟨h.1, finish tr h.2⟩

/-- **Soundness along a script and the rest, needing the rest only after an accepting run.** The
first script `s` is sound from `state` to `mid`. Suppose that after each transcript `tr` on which
every check of `s` passes, the rest `k` is sound from `mid` at the output and data that `s`
returns on `tr`. Then `s` followed by `k` is sound from `state` to `post`, at the combined error.
A run that fails a check of `s` is rejected whatever the rest does, and the rest only starts at
what `s` returns, so a script that keeps its data needs the rest to be sound at that data
alone. -/
theorem SoundAt.bind_of_accepts {s : Choreo .oracle (.base O) M Unit Unit A p}
    {k : A → Choreo .oracle (.base M) N Unit Unit B q} {d : O.Data} {state : Prop}
    {mid : A → M.Data → Prop} {post : B → N.Data → Prop}
    {err : ChallengeNode oracleRoles p → ℝ≥0∞} {cost : ChallengeNode oracleRoles q → ℝ≥0∞}
    (hs : SoundAt s d state mid err)
    (hk : ∀ tr, (∀ chk ∈ (s.eval d tr).1, chk.holds = true) →
      SoundAt (k (s.eval d tr).2.1) (s.eval d tr).2.2
        (mid (s.eval d tr).2.1 (s.eval d tr).2.2) post cost) :
    SoundAt (s.bind k) d state post
      (combineDraw (m := fun _ => ℝ≥0∞) oracleRoles p (fun _ => q) err fun _ => cost) := by
  classical
  unfold SoundAt
  rw [Choreo.uniformDraw_append]
  obtain ⟨tree⟩ := hs
  refine ⟨SoundAt.graft (Choreo.uniformDraw q) cost tree _ (fun tr => ?_)⟩
  by_cases ok : ∀ chk ∈ (s.eval d tr).1, chk.holds = true
  · refine (Classical.choice (hk tr ok)).weaken (fun hn h => hn ⟨ok, h⟩) ?_
    intro tail h
    rw [Choreo.eval_bind] at h
    exact ⟨fun chk hc => h.1 chk (List.mem_append_right _ hc), h.2⟩
  · refine SoundAt.rejected fun tail h => ok ?_
    rw [Choreo.eval_bind] at h
    exact fun chk hc => h.1 chk (List.mem_append_left _ hc)

/-- **An output that never holds** needs no challenge error. -/
theorem SoundAt.impossible {s : Choreo .oracle (.base O) M Unit Unit A p} {d : O.Data}
    {state : Prop} {post : A → M.Data → Prop} {err : ChallengeNode oracleRoles p → ℝ≥0∞}
    (h : ∀ tr, ¬ post (s.eval d tr).2.1 (s.eval d tr).2.2) :
    SoundAt s d state post err :=
  ⟨SoundAt.rejected fun tr ha => h tr ha.2⟩

/-- **A true state is sound at every error.** Soundness only bounds the runs that start from a
false state. When the state holds there is nothing to bound, whatever the script, the output
test and the error. -/
theorem SoundAt.of_holds {s : Choreo .oracle (.base O) M Unit Unit A p} {d : O.Data}
    {state : Prop} {post : A → M.Data → Prop} {err : ChallengeNode oracleRoles p → ℝ≥0∞}
    (holds : state) : SoundAt s d state post err :=
  ⟨SoundAt.trueTree.weaken (fun h => (h holds).elim) fun _ h => h⟩

/-- **Round-by-round soundness from each input.** Soundness at every input and table, from
membership in `L` to membership in `R`, is ArkLib's round-by-round soundness of the verifier. -/
theorem SoundAt.sound {s : Choreo.OracleScript A O B M p Unit Unit}
    {L : Set (A × O.Data)} {R : Set (B × M.Data)} {err : ChallengeNode oracleRoles p → ℝ≥0∞}
    (cert : ∀ a d, SoundAt (s a) d ((a, d) ∈ L) (fun b data => (b, data) ∈ R) err) :
    (Choreo.oracleVerifier s).rbrSoundnessUsing L R ⟨Choreo.uniformDraw p⟩ err := by
  refine RBRSoundnessTree.oracleVerifier_rbrSoundnessUsing _ _ _ _ _ fun ⟨a, d⟩ hn => ?_
  exact (Classical.choice (cert a d)).weaken (fun _ => hn)
    fun tr h => (Choreo.oracleVerifier_validAcceptance_iff s a d tr R).mp h

/-- **A weaker state or a stronger output test** keeps soundness at one input. -/
theorem SoundAt.weaken {s : Choreo .oracle (.base O) M Unit Unit A p} {d : O.Data}
    {state prior : Prop} {post result : A → M.Data → Prop}
    {err : ChallengeNode oracleRoles p → ℝ≥0∞} (cert : SoundAt s d state post err)
    (start : state → prior) (finish : ∀ a data, result a data → post a data) :
    SoundAt s d prior result err := by
  obtain ⟨tree⟩ := cert
  exact ⟨tree.weaken (mt start) fun _ h => ⟨h.1, finish _ _ h.2⟩⟩

/-- **Two trees of one script give a tree of both.** If `state₁` is false, an accepting run with
`post₁` true needs a bad challenge, and likewise for `state₂` and `post₂`. Then an accepting run
with both outputs true needs a bad challenge when either state is false. The error is the common
error `err`, not a sum: only the premise whose state is false is used. -/
theorem SoundAt.and {s : Choreo .oracle (.base O) M Unit Unit A p} {d : O.Data}
    {state₁ state₂ : Prop} {post₁ post₂ : A → M.Data → Prop}
    {err : ChallengeNode oracleRoles p → ℝ≥0∞}
    (cert₁ : SoundAt s d state₁ post₁ err) (cert₂ : SoundAt s d state₂ post₂ err) :
    SoundAt s d (state₁ ∧ state₂) (fun a data => post₁ a data ∧ post₂ a data) err := by
  by_cases h₁ : state₁
  · exact cert₂.weaken (fun h => ⟨h₁, h⟩) fun _ _ h => h.2
  · exact cert₁.weaken (fun h => absurd h h₁) fun _ _ h => h.1

/-- **A challenge** charges its error at the root: from a false state, the drawn `c` makes
`next c` true with probability at most the root error, and each branch is sound from
`next c`. -/
theorem SoundAt.draw {C : Type} [SampleableType C]
    {k : C → Choreo .oracle (.base O) M Unit Unit A p} {d : O.Data}
    {state : Prop} {post : A → M.Data → Prop}
    {err : ChallengeNode oracleRoles (OracleProtocolSpec.challenge C p) → ℝ≥0∞}
    (next : C → Prop)
    (bound : ¬ state → Pr{let c ← $ᵗ C}[next c] ≤ err ⟨.inl ⟨⟩, rfl⟩)
    (branches : ∀ c, SoundAt (k c) d (next c) post (errChild oracleRoles err c)) :
    SoundAt (.challenge C k) d state post err :=
  ⟨.oracleChallenge next bound fun c => Classical.choice (branches c)⟩

/-- **A message cannot turn false claims true**: the state stays the same after it. -/
theorem SoundAt.message {X : Type} {k : X → Choreo .oracle (.base O) M Unit Unit A p}
    {msg : Unit → O.Data → ProbComp ((_ : X) × Unit)}
    {d : O.Data} {state : Prop} {post : A → M.Data → Prop}
    {err : ChallengeNode oracleRoles (OracleProtocolSpec.message X fun _ => p) → ℝ≥0∞}
    (branches : ∀ x, SoundAt (k x) d state post (errChild oracleRoles err x)) :
    SoundAt (.send X msg k) d state post err :=
  ⟨.messageKeep fun x => Classical.choice (branches x)⟩

end BinaryJoltQed.Piop.Stages
