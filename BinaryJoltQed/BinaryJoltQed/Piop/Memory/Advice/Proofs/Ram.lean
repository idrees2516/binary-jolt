import BinaryJoltQed.Piop.Memory.Advice.Defs.Admitted

/-!
# The advice evaluation is a RAM evaluation

The advice reduction checks the prover's value $e$ against `adviceEvalAt`, a sum over the words of
the committed advice table. The value batch needs $e$ as the evaluation of a RAM at the RAM point
$(a, p)$: the RAM that holds the advice bytes from word $s$ on and zero elsewhere. This module
proves that the two agree when the table encodes that RAM.

The table encodes an advice RAM when every counted cell is the matching bit of the RAM, and the
RAM has no set bit outside the counted cells. The counted cells are all 64 bits of the
$q = \lfloor L/8 \rfloor$ full words, and the first $8 (L \bmod 8)$ bits of word $q$. The other
cells of the table are padding, which Rust also ignores, so the encoding leaves them free.

## Main definitions

* `Region.bitCount`: the number of advice bits in word $j$ of the region.
* `AdviceConfig.Encodes`: the committed table encodes an advice RAM.

## Main results

* `regionSum_eq_mleAt`: a sum of equality weights over the words of a region is the evaluation of
  the RAM that holds those words.
* `adviceEvalAt_eq_mleAt`: the advice evaluation is the evaluation of the encoded advice RAM.
* `CheckedConfig.adviceEvalAt_eq_mleAt`: the same on every checked configuration.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Memory.Advice

open BinaryJoltQed.Protocol BinaryJoltQed.Verifier.Transcript
open EvalContext (mleAt eqAt)

/-- **A sum over a region is a RAM evaluation.** Let a RAM of $2^a$ words have its set bits only
in the words $s, \dots, s + n - 1$, with $s + n \le 2^a$. Then summing
$\mathrm{eq}(a, s + j)\,\mathrm{lift}(M[s + j], p)$ over $j < N$, for any $N \ge n$, gives the
evaluation $\tilde M(a, p)$ of the RAM.

The word $M[k]$ of the RAM is `words k`, with `k` a natural number, so a region word $s + j$ needs
no bound check to be read. -/
theorem regionSum_eq_mleAt {A N : ℕ} (aRam : Fin A → F128) (p : Fin 6 → F128)
    (words : ℕ → BitVec 64) (start used : ℕ) (hUsed : used ≤ N) (hEnd : start + used ≤ 2 ^ A)
    (hSupport : ∀ k, words k ≠ 0 → start ≤ k ∧ k < start + used) :
    ∑ j : Fin N, eqAt aRam (start + j.val) * lift (words (start + j.val)) p =
      mleAt aRam fun k => lift (words k.val) p := by
  set g : ℕ → F128 := fun k => eqAt aRam k * lift (words k) p with hg
  have hZero : ∀ k, (k < start ∨ start + used ≤ k) → g k = 0 := by
    intro k hk
    have hWord : words k = 0 := by
      by_contra hNonzero
      have := hSupport k hNonzero
      omega
    simp [hg, hWord, lift]
  have hLhs : ∑ j : Fin N, eqAt aRam (start + j.val) * lift (words (start + j.val)) p =
      ∑ j ∈ Finset.range N, g (start + j) :=
    Fin.sum_univ_eq_sum_range (fun j => g (start + j)) N
  have hRhs : (mleAt aRam fun k => lift (words k.val) p) = ∑ k ∈ Finset.range (2 ^ A), g k := by
    rw [mleAt, ← Fin.sum_univ_eq_sum_range g]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hg, eqAt, Nat.mod_eq_of_lt k.isLt, Fin.eta]
  have hTrim : ∑ j ∈ Finset.range used, g (start + j) = ∑ j ∈ Finset.range N, g (start + j) :=
    Finset.sum_subset (Finset.range_mono hUsed) fun j _ hj =>
      hZero _ (Or.inr (by rw [Finset.mem_range] at hj; omega))
  have hShift : ∑ k ∈ Finset.Ico start (start + used), g k =
      ∑ j ∈ Finset.range used, g (start + j) := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  have hWide : ∑ k ∈ Finset.Ico start (start + used), g k = ∑ k ∈ Finset.range (2 ^ A), g k :=
    Finset.sum_subset (fun k hk => by rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega)
      fun k _ hk => hZero k (by rw [Finset.mem_Ico] at hk; omega)
  rw [hLhs, hRhs, ← hTrim, ← hShift, hWide]

variable (config : AdviceConfig)

/-- **The number of advice bits in word `j` of the region**: 64 for a full word $j < q$,
$8 (L \bmod 8)$ for word $q$, and zero after it. The full-word mask and the partial-word mask of
the summand select exactly these bits.
`crates/binary-jolt-verifier/src/advice/reduction.rs::finish` -/
def Region.bitCount (region : Region) (j : ℕ) : ℕ :=
  if j < region.fullWords then 64 else if j = region.fullWords then region.tailBits else 0

/-- **The committed table encodes the advice RAM** `advice`. Word $M[k]$ of the advice RAM is
`advice k`.
* `cell`: each counted cell of word $j$ of the table is the matching bit of the RAM word $s + j$.
  The bits commitment of the table holds bits, so this reads the bit as a field element.
* `support`: every set bit of the RAM is a counted bit of some word $s + j$ of the region.

Padding cells of the table are free, as in Rust. -/
structure AdviceConfig.Encodes (data : config.Oracle.Data) (advice : ℕ → BitVec 64) : Prop where
  /-- Each counted cell is the matching bit of the advice RAM. -/
  cell : ∀ (j : Fin (2 ^ config.region.logWords)) (b : Fin (2 ^ 6)),
    b.val < config.region.bitCount j.val →
      config.table data (wordRow j) (column (wordSlot j) b) =
        if (advice (config.region.startWord + j.val)).getLsbD b.val then 1 else 0
  /-- Every set bit of the advice RAM is counted. -/
  support : ∀ k b, (advice k).getLsbD b = true →
    ∃ j, k = config.region.startWord + j ∧ b < config.region.bitCount j

/-- The lift of the counted bits of word `j` of the table is the lift of the RAM word $s + j$. -/
private theorem wordLift_eq {data : config.Oracle.Data} {advice : ℕ → BitVec 64}
    (hEncodes : config.Encodes data advice) (p : Fin 6 → F128)
    (j : Fin (2 ^ config.region.logWords)) :
    wordLift config data p (config.region.bitCount j.val) j =
      lift (advice (config.region.startWord + j.val)) p := by
  simp only [wordLift, lift]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : b.val < config.region.bitCount j.val
  · rw [ite_eq_left hb, hEncodes.cell j b hb]
  · have hBit : (advice (config.region.startWord + j.val)).getLsbD b.val = false := by
      by_contra hSet
      obtain ⟨j', hj', hb'⟩ := hEncodes.support _ _ (by simpa only [Bool.not_eq_false] using hSet)
      have hj : j' = j.val := by omega
      exact hb (hj ▸ hb')
    rw [ite_eq_right hb, hBit]
    simp

/-- Word `j` of the summand is $\mathrm{eq}(a, s + j)\,\mathrm{lift}(M[s + j], p)$. -/
private theorem summand_eq {data : config.Oracle.Data} {advice : ℕ → BitVec 64}
    (hEncodes : config.Encodes data advice) (aRam : Fin config.logKRam → F128) (p : Fin 6 → F128)
    (j : Fin (2 ^ config.region.logWords)) :
    ∑ t, (summandFactors config aRam p data t).1 j * (summandFactors config aRam p data t).2 j =
      eqAt aRam (config.region.startWord + j.val) *
        lift (advice (config.region.startWord + j.val)) p := by
  have hZero : wordLift config data p 0 j = 0 := by simp [wordLift]
  rw [← wordLift_eq config hEncodes p j]
  simp only [Fin.sum_univ_two, summandFactors, Matrix.cons_val_zero, Matrix.cons_val_one,
    fullMask, tailMask, Region.bitCount]
  split_ifs <;> first
    | omega
    | ring1
    | (rw [hZero]; ring1)
    | (rw [show config.region.tailBits = 0 by omega, hZero]; ring1)

/-- **The advice evaluation is the evaluation of the advice RAM.** If the table encodes the
advice RAM $M$, then `adviceEvalAt` at $(a, p)$ is $\tilde M(a, p)$.

* `hWords`: the $\lceil L/8 \rceil$ words that hold advice fit the table
  (`Region.Admitted.usedWords_le_tableWords`).
* `hEnd`: those words end inside the RAM, so the equality weight reads the right word
  (`CheckedConfig.usedEnd_le`). -/
theorem adviceEvalAt_eq_mleAt (data : config.Oracle.Data) (advice : ℕ → BitVec 64)
    (hEncodes : config.Encodes data advice)
    (hWords : (config.region.byteLength + 7) / 8 ≤ 2 ^ config.region.logWords)
    (hEnd : config.region.startWord + (config.region.byteLength + 7) / 8 ≤ 2 ^ config.logKRam)
    (aRam : Fin config.logKRam → F128) (p : Fin 6 → F128) :
    adviceEvalAt config aRam p data = mleAt aRam fun k => lift (advice k.val) p := by
  rw [adviceEvalAt]
  simp only [summand_eq config hEncodes aRam p]
  refine regionSum_eq_mleAt aRam p advice _ _ hWords hEnd fun k hk => ?_
  obtain ⟨b, hb⟩ : ∃ b, (advice k).getLsbD b = true := by
    by_contra hNone
    exact hk (BitVec.eq_of_getLsbD_eq fun i _ => by
      rw [Bool.eq_false_iff.mpr (not_exists.mp hNone i)]
      simp)
  obtain ⟨j, rfl, hj⟩ := hEncodes.support k b hb
  have hFull : config.region.fullWords = config.region.byteLength / 8 := rfl
  have hTail : config.region.tailBits = config.region.byteLength % 8 * 8 := rfl
  simp only [Region.bitCount] at hj
  split_ifs at hj <;> omega

/-- **On a checked configuration, the advice evaluation is the evaluation of the advice RAM**
that the table encodes. Both premises of `adviceEvalAt_eq_mleAt` follow from the checks. -/
theorem CheckedConfig.adviceEvalAt_eq_mleAt (checked : CheckedConfig)
    (data : checked.Oracle.Data) (advice : ℕ → BitVec 64)
    (hEncodes : checked.toConfig.Encodes data advice)
    (aRam : Fin checked.toConfig.logKRam → F128) (p : Fin 6 → F128) :
    adviceEvalAt checked.toConfig aRam p data = mleAt aRam fun k => lift (advice k.val) p :=
  _root_.BinaryJoltQed.Piop.Memory.Advice.adviceEvalAt_eq_mleAt checked.toConfig data advice
    hEncodes checked.admitted.usedWords_le_tableWords checked.usedEnd_le aRam p

end BinaryJoltQed.Piop.Memory.Advice
