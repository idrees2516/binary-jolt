import BinaryJoltQed.Piop.Integer.Records.Defs.Layout

/-!
# The aligned spans of a count

`dyadicExponents` lists the set bits of a count, widest first. Each set bit gives one aligned
span of ranks or cells. This module collects the facts about that list that the M and Xbigint
record tables share.

## Main statements

* `dyadicExponents_pairwise`: the exponents fall strictly.
* `mem_dyadicExponents`: an exponent is listed exactly when it is a set bit of the count.
* `dyadicExponents_two_pow`: a power of two has one span.
* `length_dyadicExponents_le_of_lt`: a count below $2^k$ has at most $k$ spans.
* `getElem?_flatMap_map`: entry `k` of a list of equal blocks lies in block `k / L`.
-/

namespace BinaryJoltQed.Piop.Integer.Records

/-- **The span exponents of a count fall strictly**: each span is narrower than the one before.
`crates/binary-jolt-arith/src/family/capacity.rs:103` (`ranges`) -/
theorem dyadicExponents_pairwise (c : ℕ) : (dyadicExponents c).Pairwise (· > ·) := by
  unfold dyadicExponents
  rw [List.pairwise_reverse]
  exact (List.pairwise_lt_range.filter _)

/-- **An exponent is a span exponent exactly when it is a set bit of the count.**
`crates/binary-jolt-arith/src/family/capacity.rs:103` (`ranges`) -/
theorem mem_dyadicExponents {c j : ℕ} :
    j ∈ dyadicExponents c ↔ c.testBit j = true := by
  unfold dyadicExponents
  simp only [List.mem_reverse, List.mem_filter, List.mem_range, and_iff_right_iff_imp]
  intro bit
  have pos : c ≠ 0 := by
    rintro rfl
    simp at bit
  exact Nat.lt_succ_of_le ((Nat.le_log2 pos).mpr (Nat.ge_two_pow_of_testBit bit))

/-- **A span exponent is at most the top set bit** of the count. -/
theorem le_log2_of_mem_dyadicExponents {c j : ℕ} (h : j ∈ dyadicExponents c) : j ≤ c.log2 := by
  unfold dyadicExponents at h
  simp only [List.mem_reverse, List.mem_filter, List.mem_range] at h
  omega

/-- **A power of two has one span**, of its own exponent. -/
theorem dyadicExponents_two_pow (m : ℕ) : dyadicExponents (2 ^ m) = [m] := by
  unfold dyadicExponents
  rw [Nat.log2_two_pow, List.range_succ, List.filter_append,
    List.filter_eq_nil_iff.mpr fun a mem => by
      have := List.mem_range.mp mem
      simp [Nat.testBit_two_pow]
      omega]
  simp [Nat.testBit_two_pow]

/-- **A count has at most one span per bit of its binary expansion.** -/
theorem length_dyadicExponents_le (n : ℕ) : (dyadicExponents n).length ≤ n.log2 + 1 := by
  unfold dyadicExponents
  rw [List.length_reverse]
  exact le_of_le_of_eq (List.length_filter_le ..) (List.length_range ..)

/-- **A count below $2^k$ has at most $k$ spans**, one per bit below $k$. -/
theorem length_dyadicExponents_le_of_lt {n k : ℕ} (h : n < 2 ^ k) :
    (dyadicExponents n).length ≤ k := by
  rcases Nat.eq_zero_or_pos n with rfl | pos
  · simp [dyadicExponents, Nat.zero_testBit]
  · have := (Nat.log2_lt pos.ne').mpr h
    have := length_dyadicExponents_le n
    omega

/-- **Entry `k` of a list of equal blocks** is entry `k mod L` of block `k / L`, where each
block lists `m` once through `g`, and $L$ is the length of `m`.

How to read it: this is the index rule for one span list nested inside another, as the
record tables nest rank spans inside cell spans.

Why the premise: with `m` empty every block is empty, and the rule has no meaning. -/
theorem getElem?_flatMap_map {α β γ : Type} (m : List β) (g : α → β → γ)
    (hm : 0 < m.length) : ∀ (l : List α) (k : ℕ),
      (l.flatMap fun a => m.map (g a))[k]? =
        (l[k / m.length]?).bind fun a => (m[k % m.length]?).map (g a)
  | [], k => by simp
  | a :: l, k => by
    rw [List.flatMap_cons]
    by_cases hk : k < m.length
    · rw [List.getElem?_append_left (by simpa using hk), Nat.div_eq_of_lt hk,
        Nat.mod_eq_of_lt hk]
      simp [List.getElem?_map]
    · have hDiv : k / m.length = (k - m.length) / m.length + 1 :=
        Nat.div_eq_sub_div hm (by omega)
      have hMod : k % m.length = (k - m.length) % m.length := Nat.mod_eq_sub_mod (by omega)
      rw [List.getElem?_append_right (by simp; omega), getElem?_flatMap_map m g hm l,
        List.length_map, hDiv, hMod]
      simp

end BinaryJoltQed.Piop.Integer.Records
