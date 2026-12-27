import BinaryJoltQed.Piop.Chains.Proofs.Composition

/-!
# Steps on statements tagged with a layer index

A stream gives all its layers one statement type. When the statement of layer `l` has a type
`S l` that changes with `l`, the stream uses the tagged type `Σ l, S l`. This file runs a step
of layer `l` on tagged statements and shows that it keeps its security.

A tagged statement with the wrong index is outside every language of layer `l`. The lifted step
then runs the step on a fixed statement and outputs a statement with index `l`. That output lies
outside the languages after layer `l`, which have index `l + 1`. So a wrong index never helps a
cheating prover. The index is not a message: it is the verifier's own record of the layer.

## Main definitions

* `statementAt`: the statement of layer `l`, if the tagged statement has index `l`.
* `indexedLanguage`: a language of layer `l`, read on tagged statements.
* `atIndex`: a step of layer `l` run on tagged statements.

## Main statements

* `secureEmpty`, `secureDoneMap`: the step from the empty language, and a relabelling step.
* `secureAtIndex`: the tagged step keeps the security of the step of layer `l`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Chains

open scoped ENNReal
open Interactive Interaction OracleComp
open BinaryJoltQed.Piop.Hosted

variable {O : OracleBundle} {S : ℕ → Type}

/-! ### Tagged statements and their languages -/

/-- **The statement of layer `l`** inside a tagged statement `x`: `some` of it when the index of
`x` is `l`, and `none` otherwise. -/
def statementAt (l : ℕ) (x : Σ k, S k) : Option (S l) :=
  if h : x.1 = l then some (h ▸ x.2) else none

/-- **A language of layer `l` on tagged statements.** A tagged statement lies in it when its
index is `l` and its statement lies in `L`. -/
def indexedLanguage (l : ℕ) (L : Set (S l × O.Data)) : Set ((Σ k, S k) × O.Data) :=
  {z | ∃ st, statementAt l z.1 = some st ∧ (st, z.2) ∈ L}

/-- The statement of layer `l` in a statement tagged `l` is that statement. -/
@[simp] theorem statementAt_mk (l : ℕ) (st : S l) : statementAt l ⟨l, st⟩ = some st := by
  simp [statementAt]

/-- A tagged statement has a statement of layer `l` exactly when it is tagged `l`. -/
theorem statementAt_eq_some {l : ℕ} {x : Σ k, S k} {st : S l} :
    statementAt l x = some st ↔ x = ⟨l, st⟩ := by
  obtain ⟨k, y⟩ := x
  unfold statementAt
  split_ifs with h
  · subst h
    simp
  · simp only [false_iff]
    exact fun e => h (Sigma.mk.inj e).1

/-- A statement tagged `l` lies in the language of layer `l` exactly when it lies in `L`. -/
@[simp] theorem mk_mem_indexedLanguage {l : ℕ} {L : Set (S l × O.Data)} {st : S l}
    {d : O.Data} : ((⟨l, st⟩ : Σ k, S k), d) ∈ indexedLanguage l L ↔ (st, d) ∈ L := by
  simp [indexedLanguage]

/-- A member of the language of layer `l` is tagged `l`. -/
theorem index_of_mem_indexedLanguage {l : ℕ} {L : Set (S l × O.Data)}
    {z : (Σ k, S k) × O.Data} (h : z ∈ indexedLanguage l L) : z.1.1 = l := by
  obtain ⟨st, hst, -⟩ := h
  rw [statementAt_eq_some.mp hst]

/-- A side condition on the data commutes with reading a language on tagged statements. -/
theorem restrict_indexedLanguage (l : ℕ) (L : Set (S l × O.Data)) (extra : O.Data → Prop) :
    restrict (indexedLanguage l L) extra = indexedLanguage l (restrict L extra) := by
  ext z
  simp only [restrict, indexedLanguage, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨st, h, hL⟩, he⟩
    exact ⟨st, h, hL, he⟩
  · rintro ⟨st, h, hL, he⟩
    exact ⟨⟨st, h, hL⟩, he⟩

/-! ### Steps on tagged statements -/

/-- **A step of layer `l` on tagged statements.** On a statement tagged `l` it runs `s` and
tags the output `l + 1`. On any other statement it runs `s` on the fixed statement `fallback`
and outputs `fallback` tagged `l`. Its messages and challenges are those of `s`. -/
def atIndex {p : OracleProtocolSpec} (l : ℕ) (fallback : S l) (s : Step O (S l) (S (l + 1)) p) :
    Step O (Σ k, S k) (Σ k, S k) p :=
  fun x => (s ((statementAt l x).getD fallback)).mapStmt fun y =>
    if (statementAt l x).isSome then ⟨l + 1, y⟩ else ⟨l, fallback⟩

section Security

variable {X Y : Type} {p : OracleProtocolSpec} [Choreo.HasUniformChallenges p] {ok : Prop}

/-- **Every step is secure from the empty language to the empty language.** No input is in the
input language, so completeness is empty. No output is in the output language, so the verifier
never accepts into it. -/
theorem secureEmpty (s : Step O X Y p) (e : ChallengeNode oracleRoles p → ℝ≥0∞) :
    Secure ok s ∅ ∅ ∅ e where
  complete _ := by
    rintro x w hx
    simp at hx
  sound := by
    rw [OracleVerifier.rbrSoundnessUsing_iff]
    refine ⟨{
      toFun := fun _ _ _ => False
      emptyTranscript := fun _ h => h.elim
      proverMove := fun _ _ _ _ _ _ => id
      fullTranscript := fun _ _ x _ hacc => by
        simpa using ((Choreo.oracleVerifier_validAcceptance_iff s x.1 x.2 _ ∅).mp hacc).2
    }, ?_⟩
    intros
    simp

/-- **A step that relabels its input is secure** at no error, from `L` to `M`, when the relabel
`f` maps exactly the members of `L` into `M`. -/
theorem secureDoneMap (f : X → Y) {L : Set (X × O.Data)} {M : Set (Y × O.Data)}
    (h : ∀ x d, (f x, d) ∈ M ↔ (x, d) ∈ L) :
    Secure ok (fun x => Choreo.done (Q := Unit) (f x) (OracleMap.id O)) L M M (fun _ => 0) :=
  Secure.specialize (s := fun _ y => Choreo.done (Q := Unit) y (OracleMap.id O))
    (mid := fun _ => M) f h fun _ => doneSecure M

/-- **A step of layer `l` keeps its security on tagged statements.** If `s` is secure from `L`
to `H` and `C`, then `atIndex l fallback s` is secure between the same languages read on tagged
statements, with the same error. A statement with another tag is outside the input language. Its
output is tagged `l`, so it lies outside the output languages. -/
theorem secureAtIndex (l : ℕ) (fallback : S l) {s : Step O (S l) (S (l + 1)) p}
    {L : Set (S l × O.Data)} {H C : Set (S (l + 1) × O.Data)}
    {e : ChallengeNode oracleRoles p → ℝ≥0∞} (hs : Secure ok s L H C e) :
    Secure ok (atIndex l fallback s) (indexedLanguage l L) (indexedLanguage (l + 1) H)
      (indexedLanguage (l + 1) C) e := by
  unfold atIndex
  refine Secure.specialize (s := fun x st => (s st).mapStmt fun y =>
      if (statementAt l x).isSome then (⟨l + 1, y⟩ : Σ k, S k) else ⟨l, fallback⟩)
    (mid := fun x => if (statementAt l x).isSome then L else ∅)
    (fun x => (statementAt l x).getD fallback) (fun x d => ?_) fun x => ?_
  · cases h : statementAt l x with
    | none => simp [indexedLanguage, h]
    | some st => simp [indexedLanguage, h]
  · cases h : statementAt l x with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
      refine secureMapStmt (fun _ _ hy => by simp at hy) (fun _ _ hy => ?_) (secureEmpty s e)
      exact absurd (index_of_mem_indexedLanguage hy) (by simp)
    | some st =>
      simp only [Option.isSome_some, ite_true]
      exact secureMapStmt (fun _ _ hy => mk_mem_indexedLanguage.mpr hy)
        (fun _ _ hy => mk_mem_indexedLanguage.mp hy) hs

end Security

end BinaryJoltQed.Piop.Chains
