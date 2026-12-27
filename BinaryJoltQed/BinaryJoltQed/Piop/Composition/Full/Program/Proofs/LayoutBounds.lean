import BinaryJoltQed.Verifier.Memory
import BinaryJoltQed.Verifier.CodeCoverage.Ranges

/-!
# Three bounds of the memory layout and the code

Three facts about the statement's memory layout, stated publicly for the full-configuration
proofs. The epoch-1 files prove them as private lemmas. This module proves them again from
public definitions, so the full-configuration proofs that use these three facts need no
`open private`. Other full-configuration modules still open private lemmas of the epoch-1
files.

* A canonical layout's lowest address is at least `2^30`. Both advice segments start inside the
  I/O region, which ends below `RAM_START_ADDRESS`.
* A valid row of the program table lies below its extent.
* Each code byte lies in a protected word. The protected words cover the code range.

## Main statements

* `Transcript.MemoryLayout.canonical_lowestAddress_ge`: the lowest address is at least `2^30`.
* `BytecodeRows.lt_extent_of_valid`: a valid row lies below the extent.
* `protectedWordsOf_covers_code`: a word that holds a code byte is protected.
-/

namespace BinaryJoltQed.Verifier

open Protocol
open Transcript

/-- A checked sum is exact and fits a platform word. -/
private theorem checkedSum_ok {xs : List ℕ} {v : ℕ} (h : checkedSum xs = .ok v) :
    v = xs.sum ∧ v < 2 ^ 64 := by
  unfold checkedSum at h
  split at h <;> cases h
  exact ⟨rfl, by assumption⟩

/-- The power-of-two I/O region is smaller than `RAM_START_ADDRESS`, so at most `2^30`. -/
private theorem ioSize_le {size bytes : ℕ} (hs : checkedSum [8 * nextPow2 size] = .ok bytes)
    (hb : ¬ramStart ≤ bytes) : bytes ≤ 2 ^ 30 := by
  obtain ⟨rfl, _⟩ := checkedSum_ok hs
  simp only [List.sum_singleton, ramStart, nextPow2] at hb ⊢
  split
  · decide
  · rename_i h
    rw [ite_eq_right h] at hb
    by_cases he : Nat.log2 (size - 1) + 1 ≤ 27
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) he
      omega
    · have := Nat.pow_le_pow_right (by decide : 0 < 2)
        (by omega : 28 ≤ Nat.log2 (size - 1) + 1)
      omega

/-- **A canonical layout's lowest address is at least `2^30`.** The lowest address is the
smaller start of the two advice segments. Both start inside the I/O region, at or above
`RAM_START_ADDRESS` minus the region's size. That size is a power of two below `2^31`.

Why it matters: the RAM window then starts above the platform's low addresses.
`crates/binary-jolt-verifier/src/statement.rs::Statement::check_device` -/
theorem Transcript.MemoryLayout.canonical_lowestAddress_ge {m layout : MemoryLayout}
    (hc : m.canonical = .ok layout) : 2 ^ 30 ≤ layout.lowestAddress := by
  unfold MemoryLayout.canonical at hc
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hc
  repeat' split at hc
  all_goals cases hc
  all_goals
    simp only [MemoryLayout.lowestAddress, Nat.toUInt64, UInt64.toNat_ofNat', ramStart]
    rename_i hsize hlt _ _ _ hsum _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    have bound := ioSize_le hsize hlt
    have add := checkedSum_ok hsum
    simp only [List.sum_cons, List.sum_nil, ramStart] at add
    omega

/-- **A valid row lies below the extent.** Let row `k` of the program table be inside the table
and carry the valid flag, bit 2 of its flags. Then `k` is below the table's extent.

Why it matters: the extent bounds the code range, so a valid row's bytes are code bytes.
`crates/binary-jolt-arith/src/bytecode/table.rs::Bytecode::extent` -/
theorem BytecodeRows.lt_extent_of_valid (rows : BytecodeRows) (k : ℕ)
    (hk : k < rows.flags.size) (hv : (rows.flags.getD k 0).toBitVec.getLsbD 2 = true) :
    k < rows.extent := by
  unfold BytecodeRows.extent
  generalize rows.flags.size = n at hk ⊢
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    split
    · exact hk
    · have hne : k ≠ n := by rintro rfl; contradiction
      exact ih (by omega)

/-- **A word that holds a code byte is protected.** Let `protectedWordsOf` succeed on the layout,
the PC base `pc` and `extent` rows. Let the address `a` lie in the code range `[pc, pc + 4 extent)`.
Then the RAM word `k` that holds `a` is a protected word.

How to read the Lean: `hword` says word `k` holds `a`, at eight bytes per word from the lowest
address. The code range is one of the merged protected ranges.
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::RamProtection::draw` -/
theorem protectedWordsOf_covers_code {n : ℕ} (m : Transcript.MemoryLayout) (pc extent : ℕ)
    (ws : List (ℕ × ℕ)) (hp : protectedWordsOf m pc extent (2 ^ n) = .ok ws)
    (k : Fin (2 ^ n)) (a : ℕ) (hlo : pc ≤ a) (hhi : a < pc + 4 * extent)
    (hword : m.lowestAddress + 8 * k.val ≤ a ∧ a < m.lowestAddress + 8 * k.val + 8) :
    ProtectedWord ws k := by
  unfold protectedWordsOf at hp
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hp
  split at hp
  · cases hp
  split at hp
  · cases hp
  split at hp
  · cases hp
  cases hp
  apply protected_merge
  · intro r hr
    obtain ⟨x, _, hx⟩ := List.mem_filterMap.mp hr
    split at hx
    · cases hx
      simp only
      omega
    · cases hx
  · let s := max pc m.lowestAddress
    let e := min (pc + 4 * extent) (m.lowestAddress + 8 * 2 ^ n)
    have hs : s ≤ a := by dsimp [s]; omega
    have he : a < e := by dsimp [e]; omega
    refine ⟨((s - m.lowestAddress) / 8, (e - m.lowestAddress + 7) / 8), ?_, ?_⟩
    · exact List.mem_filterMap.mpr ⟨(pc, pc + 4 * extent), List.mem_cons_self,
        ite_eq_left (hs.trans_lt he)⟩
    · simp only
      omega

end BinaryJoltQed.Verifier
