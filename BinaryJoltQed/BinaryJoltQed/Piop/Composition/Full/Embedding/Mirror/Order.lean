import BinaryJoltQed.Piop.Composition.Full.Embedding.Mirror.Geometry

/-!
# The orders of the two placement searches

The placement mirror keeps the first candidate of least key under `leastBy`, the lexicographic
order `keyLess` on lists of numbers. Today's model sorts its candidates with `List.mergeSort` under
the strict order `Candidate.before` and keeps the head. This module shows that both pick a least
element, so that two searches over the same candidates with injective keys pick the same one.

`Candidate.before` is `keyLess` on the rank `candidateRank`: the committed sheets, word sharing,
alignment and the native key. A merge sort under a strict order whose incomparability is equality
of keys puts a least element first, even though `List.pairwise_mergeSort` needs a total order.

## Main results

* `Full.keyLess_trans`, `Full.keyLess_total`: `keyLess` is a strict total order.
* `Full.leastBy_least`: `leastBy` returns a least item of the list.
* `Full.mergeSort_head_least`: the head of a merge sort under `keyLess` of a key is least.
* `before_eq_keyLess`: `Candidate.before` is `keyLess` on `candidateRank`.
-/

namespace BinaryJoltQed.Full

/-- No key precedes itself. -/
theorem keyLess_irrefl : ∀ a : List ℕ, keyLess a a = false
  | [] => rfl
  | a :: as => by simp [keyLess, keyLess_irrefl as]

/-- **The key order is transitive.** -/
theorem keyLess_trans : ∀ {a b c : List ℕ},
    keyLess a b = true → keyLess b c = true → keyLess a c = true
  | [], [], _, h, _ => by simp [keyLess] at h
  | [], _ :: _, [], _, h => by simp [keyLess] at h
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h, _ => by simp [keyLess] at h
  | _ :: _, _ :: _, [], _, h => by simp [keyLess] at h
  | x :: xs, y :: ys, z :: zs, h₁, h₂ => by
    simp only [keyLess, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      at h₁ h₂ ⊢
    rcases h₁ with h₁ | ⟨rfl, h₁⟩ <;> rcases h₂ with h₂ | ⟨rfl, h₂⟩
    · exact Or.inl (Nat.lt_trans h₁ h₂)
    · exact Or.inl h₁
    · exact Or.inl h₂
    · exact Or.inr ⟨rfl, keyLess_trans h₁ h₂⟩

/-- **The key order is total: two keys neither of which precedes the other are equal.** -/
theorem keyLess_total : ∀ {a b : List ℕ}, keyLess a b = false → keyLess b a = false → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp [keyLess] at h
  | _ :: _, [], _, h => by simp [keyLess] at h
  | x :: xs, y :: ys, h₁, h₂ => by
    simp only [← Bool.not_eq_true, keyLess, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq, not_or, not_and] at h₁ h₂
    have xy := h₁.1
    have yx := h₂.1
    obtain rfl : x = y := by omega
    rw [keyLess_total (Bool.eq_false_iff.mpr (h₁.2 rfl)) (Bool.eq_false_iff.mpr (h₂.2 rfl))]

/-- A key below `c` is below `b` or `b` is below `c`. -/
theorem keyLess_or {a b c : List ℕ} (h : keyLess a c = true) :
    keyLess a b = true ∨ keyLess b c = true := by
  cases ab : keyLess a b
  · cases hba : keyLess b a
    · rw [← keyLess_total ab hba]
      exact Or.inr h
    · exact Or.inr (keyLess_trans hba h)
  · exact Or.inl rfl

variable {α : Type}

private theorem leastBy_append_none {key : α → List ℕ} {l : List α} (x : α)
    (h : leastBy key l = none) : leastBy key (l ++ [x]) = some x := by
  unfold leastBy at h ⊢
  rw [List.foldl_append, h]
  rfl

private theorem leastBy_append_some {key : α → List ℕ} {l : List α} {c : α} (x : α)
    (h : leastBy key l = some c) :
    leastBy key (l ++ [x]) = if keyLess (key x) (key c) then some x else some c := by
  unfold leastBy at h ⊢
  rw [List.foldl_append, h]
  rfl

private theorem leastBy_eq_none {key : α → List ℕ} {l : List α} (h : leastBy key l = none) :
    l = [] := by
  cases l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l x =>
    cases hl : leastBy key l with
    | none => rw [leastBy_append_none x hl] at h; cases h
    | some c => rw [leastBy_append_some x hl] at h; split at h <;> cases h

/-- **`leastBy` returns a least item.** No item of the list has a key below the returned one's.

Read `leastBy_least key chosen`. -/
theorem leastBy_least (key : α → List ℕ) {items : List α} {m : α}
    (chosen : leastBy key items = some m) :
    m ∈ items ∧ ∀ x ∈ items, keyLess (key x) (key m) = false := by
  induction items using List.reverseRecOn generalizing m with
  | nil => cases chosen
  | append_singleton l x ih =>
    cases hl : leastBy key l with
    | none =>
      rw [leastBy_append_none x hl] at chosen
      cases chosen
      obtain rfl := leastBy_eq_none hl
      simp [keyLess_irrefl]
    | some c =>
      obtain ⟨mem, least⟩ := ih hl
      rw [leastBy_append_some x hl] at chosen
      split at chosen
      · next below =>
        cases chosen
        refine ⟨List.mem_append_right _ (List.mem_singleton_self _), fun y hy => ?_⟩
        rcases List.mem_append.mp hy with hy | hy
        · cases yx : keyLess (key y) (key x)
          · rfl
          · exact absurd (keyLess_trans yx below) (by simp [least y hy])
        · rw [List.mem_singleton.mp hy]
          exact keyLess_irrefl _
      · next above =>
        cases chosen
        refine ⟨List.mem_append_left _ mem, fun y hy => ?_⟩
        rcases List.mem_append.mp hy with hy | hy
        · exact least y hy
        · rw [List.mem_singleton.mp hy]
          exact Bool.eq_false_iff.mpr above

/-- The head of a merge of two lists, each headed by a least item, is least in both. -/
private theorem merge_head_least (key : α → List ℕ) : ∀ (xs ys : List α),
    (∀ c ∈ xs.head?, ∀ x ∈ xs, keyLess (key x) (key c) = false) →
    (∀ c ∈ ys.head?, ∀ y ∈ ys, keyLess (key y) (key c) = false) →
    ∀ c ∈ (xs.merge ys fun a b => keyLess (key a) (key b)).head?,
      ∀ z ∈ xs ++ ys, keyLess (key z) (key c) = false
  | [], ys, _, least => by simpa using least
  | x :: xs, [], least, _ => by simpa using least
  | x :: xs, y :: ys, leastX, leastY => by
    intro c hc z hz
    rw [List.cons_merge_cons] at hc
    have hx := leastX x rfl
    have hy := leastY y rfl
    split at hc
    · next below =>
      obtain rfl : x = c := by simpa using hc
      rcases List.mem_append.mp hz with hz | hz
      · exact hx z hz
      · cases zx : keyLess (key z) (key x)
        · rfl
        · exact absurd (keyLess_trans zx below) (by simp [hy z hz])
    · next above =>
      obtain rfl : y = c := by simpa using hc
      rcases List.mem_append.mp hz with hz | hz
      · cases zy : keyLess (key z) (key y)
        · rfl
        · rcases keyLess_or (b := key x) zy with zx | xy
          · exact absurd zx (by simp [hx z hz])
          · exact absurd xy above
      · exact hy z hz

open List.MergeSort.Internal in
private theorem mergeSort_least (key : α → List ℕ) : ∀ (l : List α),
    ∀ c ∈ (l.mergeSort fun a b => keyLess (key a) (key b)).head?,
      ∀ x ∈ l.mergeSort fun a b => keyLess (key a) (key b), keyLess (key x) (key c) = false
  | [], c, hc => by simp at hc
  | [a], c, hc => by
    simp only [List.mergeSort_singleton, List.head?_cons, Option.mem_def, Option.some.injEq] at hc
    subst hc
    intro x hx
    rw [List.mem_singleton.mp (List.mem_mergeSort.mp hx)]
    exact keyLess_irrefl _
  | a :: b :: xs, c, hc => by
    intro x hx
    simp only [List.mergeSort] at hc hx
    have : (splitInTwo ⟨a :: b :: xs, rfl⟩).1.1.length < xs.length + 1 + 1 := by
      simp [splitInTwo_fst]; omega
    have : (splitInTwo ⟨a :: b :: xs, rfl⟩).2.1.length < xs.length + 1 + 1 := by
      simp [splitInTwo_snd]; omega
    exact merge_head_least key _ _ (mergeSort_least key _) (mergeSort_least key _) c hc x
      (List.mem_append.mpr (List.mem_merge.mp hx))
termination_by l => l.length

/-- **The head of a merge sort under the key order is a least item.** This holds although the
order is strict: two items that neither precedes have equal keys.

Read `mergeSort_head_least key head`. -/
theorem mergeSort_head_least (key : α → List ℕ) {l : List α} {c : α}
    (head : (l.mergeSort fun a b => keyLess (key a) (key b)).head? = some c) :
    c ∈ l ∧ ∀ x ∈ l, keyLess (key x) (key c) = false :=
  ⟨List.mem_mergeSort.mp (List.mem_of_mem_head? head),
    fun x hx => mergeSort_least key l c head x (List.mem_mergeSort.mpr hx)⟩

/-- Appending the same last entry to two keys of equal length keeps their order. -/
theorem keyLess_append_singleton : ∀ (a b : List ℕ) (d : ℕ), a.length = b.length →
    keyLess (a ++ [d]) (b ++ [d]) = keyLess a b
  | [], [], d, _ => by simp [keyLess]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | x :: xs, y :: ys, d, h => by
    simp only [List.cons_append, keyLess]
    rw [keyLess_append_singleton xs ys d (by simpa using h)]

end BinaryJoltQed.Full

namespace BinaryJoltQed.Spec.Full.Epoch1

/-- The rank of a candidate of today's search: the committed sheets, word sharing, alignment and
the four entries of the native key. `Candidate.before` compares ranks in order. -/
def candidateRank (candidate : Spec.Candidate) : List ℕ :=
  [candidate.placement.logSheets, candidate.mixed.toNat, candidate.narrowed.toNat,
    candidate.nativeKey.1, candidate.nativeKey.2.1, candidate.nativeKey.2.2.1,
    candidate.nativeKey.2.2.2]

/-- **Today's candidate order is the key order on ranks.**

Read `before_eq_keyLess`.

`crates/binary-jolt-verifier/src/stages/link/binary/descriptor.rs::RetainedChoices::choose`,
`crates/binary-jolt-arith/src/family/unified_layout.rs::UnifiedPlan::select_with` -/
theorem before_eq_keyLess :
    Spec.Candidate.before = fun a b => _root_.BinaryJoltQed.Full.keyLess (candidateRank a)
      (candidateRank b) := by
  funext a b
  obtain ⟨⟨_, _, s, _, _⟩, ⟨k₁, k₂, k₃, k₄⟩, m, n⟩ := a
  obtain ⟨⟨_, _, s', _, _⟩, ⟨k₁', k₂', k₃', k₄'⟩, m', n'⟩ := b
  simp only [Spec.Candidate.before, candidateRank, _root_.BinaryJoltQed.Full.keyLess,
    Verifier.keyLt, Bool.and_false, Bool.or_false]
  by_cases hs : s = s'
  · subst hs
    cases m <;> cases m' <;> cases n <;> cases n' <;> simp
  · simp [hs]

end BinaryJoltQed.Spec.Full.Epoch1
