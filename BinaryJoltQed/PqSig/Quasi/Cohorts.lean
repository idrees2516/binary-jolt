/-
The multi-cohort coverage lemma of the QUASI paper's Section 4.2 — the construction that takes
the party count beyond the single codeword's 187-byte bound — proven generically in core Lean.

The construction: `K` cohorts of at most `m̂` parties each, contiguous blocks of `s` parties,
party `i` of block `g` on codeword coordinate `i mod s`, distinct within its cohort. The lemma
the security argument needs (the paper's): any set of `f + 1` parties collectively covers at
least `⌈(f + 1) / K⌉` distinct coordinates — some cohort holds that many of them, and within a
cohort the coordinates are distinct. When `f + 1 > (m − 1) K`, that count is at least `m`, and
`m` distinct coordinates determine the statement under the Reed–Solomon minimum distance.

The proof is the pigeonhole: if every cohort held at most `t` of the parties, the parties would
number at most `t · K`. `covers_at_least_m` is the lemma as the paper uses it; the biggest
cohort's parties' coordinates are the witness list, distinct by construction.
-/

namespace BinaryJoltQed.PqSig.Cohorts

/-! ### Sums over lists -/

/-- The sum of a list of naturals. -/
def sum : List Nat → Nat
  | [] => 0
  | a :: t => a + sum t

@[simp] theorem sum_nil : sum [] = 0 := rfl

@[simp] theorem sum_cons (a : Nat) (t : List Nat) : sum (a :: t) = a + sum t := rfl

theorem sum_append (l r : List Nat) : sum (l ++ r) = sum l + sum r := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [sum, ih]; omega

theorem sum_map_append (F : Nat → Nat) (l r : List Nat) :
    sum ((l ++ r).map F) = sum (l.map F) + sum (r.map F) := by
  induction l with
  | nil => simp
  | cons a t ih => simp [List.map_cons, ih]; omega

/-- Every element below `t` bounds the sum by `t` times the length. -/
theorem sum_le_of_all_le (l : List Nat) (t : Nat) (h : ∀ a ∈ l, a ≤ t) :
    sum l ≤ t * l.length := by
  induction l with
  | nil => simp; omega
  | cons a t ih =>
    have ih := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have a_le : a ≤ t := h a (by simp)
    simp only [List.length_cons, sum_cons] at ih ⊢
    omega

/-- Bumping one slot of a sum over the first `K` naturals. -/
theorem sum_bump (F : Nat → Nat) (d g₀ : Nat) (K : Nat) (hg₀ : g₀ < K) :
    sum ((List.range K).map (fun g => F g + (if g = g₀ then d else 0)))
      = sum ((List.range K).map F) + d := by
  induction K with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq hg₀ with hg | hg
    · have ih := ih hg
      rw [List.range_succ, List.map_append, List.map_append, sum_map_append, sum_map_append]
      simp only [List.map_cons, List.map_nil, sum_nil, sum_cons, Nat.add_assoc]
      by_cases hk : k = g₀
      · subst hk; simp at ih ⊢; omega
      · simp [hk]; omega
    · subst hg
      have hg : k < k + 1 := by omega
      rw [List.range_succ, List.map_append, List.map_append, sum_map_append, sum_map_append]
      simp only [List.map_cons, List.map_nil, sum_nil, sum_cons]
      have map_eq : (List.range k).map (fun g => F g + (if g = k then d else 0))
          = (List.range k).map F := by
        apply List.map_congr_left
        intro g hg
        have : g ≠ k := by
          have := List.mem_range.mp hg
          omega
        simp [this]
      rw [map_eq, Nat.add_comm]
      simp; omega

/-! ### The pigeonhole -/

/-- How many of the parties sit in cohort `g`. -/
def cohortLen (parties : List Nat) (cohort : Nat → Nat) (g : Nat) : Nat :=
  (parties.filter (fun p => cohort p == g)).length

/-- The head lands in its own cohort's count alone. -/
theorem cohortLen_cons (p : Nat) (t : List Nat) (cohort : Nat → Nat) (g : Nat) :
    cohortLen (p :: t) cohort g
        = cohortLen t cohort g + (if g = cohort p then 1 else 0) := by
  unfold cohortLen
  by_cases hcp : g = cohort p
  · subst hcp
    have filter_cons : (p :: t).filter (fun q => cohort q == g) = p :: t.filter (fun q => cohort q == g) := by
      simp [hcp]
    rw [filter_cons, List.length_cons]
    simp; omega
  · have filter_cons : (p :: t).filter (fun q => cohort q == g) = t.filter (fun q => cohort q == g) := by
      simp [hcp]
    rw [filter_cons]
    simp; omega

/-- The cohort sizes together count the parties: each party belongs to exactly one cohort. -/
theorem cohortLens_sum (parties : List Nat) (cohort : Nat → Nat) (K : Nat)
    (hcov : ∀ p ∈ parties, cohort p < K) :
    sum ((List.range K).map (cohortLen parties cohort)) = parties.length := by
  induction parties with
  | nil => simp [cohortLen, List.filter_nil, List.map_nil]
  | cons p t ih =>
    have ih := ih (fun q hq => hcov q (List.mem_cons_of_mem _ hq))
    have hg : cohort p < K := hcov p (by simp)
    have map_eq : (List.range K).map (cohortLen (p :: t) cohort)
        = (List.range K).map (fun g => cohortLen t cohort g + (if g = cohort p then 1 else 0)) := by
      apply List.map_congr_left
      intro g _
      exact cohortLen_cons p t cohort g
    rw [map_eq, sum_bump (fun g => cohortLen t cohort g) 1 (cohort p) K hg]
    simp only [List.length_cons]
    omega

/-- The pigeonhole as the construction uses it: more than `t · K` parties put `t + 1` of them
in one cohort. -/
theorem some_cohort_holds_many (parties : List Nat) (cohort : Nat → Nat) (K t : Nat)
    (hk : 0 < K) (hcov : ∀ p ∈ parties, cohort p < K)
    (hmore : t * K < parties.length) :
    ∃ g, g < K ∧ t < cohortLen parties cohort g := by
  by_contra contra
  push_neg at contra
  have bound : ∀ g, cohortLen parties cohort g ≤ t := by
    intro g
    by_cases hg : g < K
    · exact contra g hg
    · unfold cohortLen
      have filter_nil : parties.filter (fun p => cohort p == g) = [] := by
        by_cases hl : parties = []
        · subst hl; rfl
        · exfalso
          obtain ⟨p, hp⟩ := List.exists_of_ne_nil hl
          have := hcov p hp
          have := (List.mem_filter.mp hp).2
          have : g = cohort p := by simpa using beq_iff_eq.mp this
          omega
      rw [filter_nil, List.length_nil]
  have sum_le := sum_le_of_all_le ((List.range K).map (cohortLen parties cohort)) t
    (by intro a ha; exact bound a)
  have total := cohortLens_sum parties cohort K hcov
  rw [← total] at sum_le
  have lengths : ((List.range K).map (cohortLen parties cohort)).length = K := by
    simp [List.length_map, List.length_range]
  rw [lengths] at sum_le
  omega

/-! ### Distinct coordinates -/

/-- A filter keeps the list without repetition. -/
theorem nodup_filter {α : Type _} [DecidableEq α] (p : α → Bool) (l : List α) (h : l.Nodup) :
    (l.filter p).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have nodup_t : t.Nodup := (List.pairwise_cons.mp h).2
    have ih := ih nodup_t
    by_cases pa : p a
    · rw [List.filter_cons_of_true pa]
      refine List.pairwise_cons.mpr ⟨?_, ih⟩
      intro b hb
      have bt : b ∈ t := List.mem_of_mem_filter hb
      have ab : a ≠ b := fun eq => (List.pairwise_cons.mp h).1 b bt (eq ▸ rfl)
      exact ab (by simp_all)
    · rw [List.filter_cons_of_false pa]
      exact ih

/-- An injective map keeps the list without repetition. -/
theorem nodup_map_inj {α : Type _} (f : α → α) (l : List α) (h : l.Nodup)
    (inj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → f a ≠ f b) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have nodup_t : t.Nodup := (List.pairwise_cons.mp h).2
    have ih := ih nodup_t (fun b hb c hc bc => inj b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc) bc)
    rw [List.map_cons]
    refine List.pairwise_cons.mpr ⟨?_, ih⟩
    intro fb hfb
    obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hfb
    have ab : a ≠ b := fun eq => (List.pairwise_cons.mp h).1 b (List.mem_cons_of_mem _ hb) (eq ▸ rfl)
    have fab : f a ≠ f b := inj a (by simp) b (List.mem_cons_of_mem _ hb) ab
    omega [hfb ▸ fab]

/-! ### The coverage lemma -/

/-- The coordinates the parties of cohort `g` cover, in party order. -/
def coveredCoords (parties : List Nat) (cohort coords : Nat → Nat) (g : Nat) : List Nat :=
  (parties.filter (fun p => cohort p == g)).map coords

/-- The paper's coverage lemma: more than `(m − 1) · K` distinct parties on `K` cohorts, each
cohort's coordinates distinct, cover at least `m` distinct coordinates. -/
theorem covers_at_least_m (parties : List Nat) (cohort coords : Nat → Nat) (m K : Nat)
    (hk : 0 < K) (hcov : ∀ p ∈ parties, cohort p < K) (nodup : parties.Nodup)
    (hmore : (m - 1) * K < parties.length)
    (hdist : ∀ p ∈ parties, ∀ q ∈ parties, p ≠ q → cohort p = cohort q → coords p ≠ coords q) :
    ∃ cs : List Nat, cs.Nodup ∧ m ≤ cs.length ∧ ∀ c ∈ cs, ∃ p ∈ parties, coords p = c := by
  obtain ⟨g, hg, hmany⟩ := some_cohort_holds_many parties cohort K (m - 1) hk hcov hmore
  refine ⟨coveredCoords parties cohort coords g, ?_, ?_, ?_⟩
  · -- The coordinates of one cohort's distinct parties are distinct.
    have filter_nodup : (parties.filter (fun p => cohort p == g)).Nodup :=
      nodup_filter (fun p => cohort p == g) parties nodup
    exact nodup_map_inj coords (parties.filter (fun p => cohort p == g)) filter_nodup
      (by intro a ha b hb ab
        have cohort_eq : cohort a = cohort b := by
          have ha' := (List.mem_filter.mp ha).2
          have hb' := (List.mem_filter.mp hb).2
          simpa [beq_iff_eq] using ha', hb'
        exact hdist a (List.mem_of_mem_filter ha) b (List.mem_of_mem_filter hb) ab cohort_eq)
  · -- The biggest cohort holds at least `m` parties; the map keeps the count.
    have length_map : (parties.filter (fun p => cohort p == g)).map coords
        = coveredCoords parties cohort coords g := rfl
    have filter_len : m ≤ (parties.filter (fun p => cohort p == g)).length := hmany
    rw [length_map, List.length_map]
    exact filter_len
  · intro c hc
    obtain ⟨p, hp, hc⟩ := List.mem_map.mp hc
    exact ⟨p, (List.mem_filter.mp hp).1, hc⟩

end BinaryJoltQed.PqSig.Cohorts
