import BinaryJoltQed.Piop.Straddle.Proofs.Equations

/-!
# The store residual on the bits it reads

The masked part of a store's bit equation reads the two old words only on lanes 0 and 1 and
below bit 64. A witness that gathers the old words from the RAM history may hold anything past
those bits, for example zero past the RAM window, so it need not be the bits of a 128-bit pair as
a function. The store equations of `residual_store_iff` hold for such a witness as soon as its old
words agree with the pair on the bits that the equation reads.

## Main results

* `forward_store_congr`: the masked part depends only on the bits it reads.
* `residual_store_iff_of_agree`: the residual of a live store rank under that agreement.

## References

* `crates/binary-jolt-verifier/src/stages/reduce/ports/straddle/words.rs::delta_words`
  (lines 49-59): bit $z$ of lane $\ell$ reads bit $64\ell + z$ of the old pair.
-/

namespace BinaryJoltQed.Piop.Straddle

open BinaryJoltQed.Piop.Reduce.Ports (StraddlePair)

/-- **The masked part of a store's equation reads lanes 0 and 1 below bit 64**: two old-word
tables that agree there give the same equation on every output bit. -/
theorem forward_store_congr {F : Type} [CommRing F] (pair : StraddlePair) (S : ℕ → F)
    {M M' : ℕ → ℕ → F}
    (agree : ∀ lane < 2, ∀ z < 64, M lane z = M' lane z) (i : ℕ) :
    forward .store pair S M i = forward .store pair S M' i := by
  simp only [forward]
  split_ifs with hi
  · rw [agree (i / 64) (by omega) (i % 64) (Nat.mod_lt _ (by norm_num))]
  · rfl

variable {F : Type} [Field F] [CharP F 2]

/-- **The residual of a live store rank, on the bits it reads.** As `residual_store_iff`, when the
old words of the rank agree with the bits of `old` on lanes 0 and 1 below bit 64: the residual
vanishes on all 128 output bits exactly when the committed increment of the rank holds the store
increment of its class, lane by lane. -/
theorem residual_store_iff_of_agree (shape : ValueShape .store) (valid : shape.Valid)
    (w : ValueWitness F) {g : ℕ} {h : Fin Family.store.flagCount} {j : ℕ}
    (hu : shape.census.unrank g = some (h, j)) (source : BitVec 64) (old : BitVec 128)
    (hsource : w.sources .rdPreValue (w.pointer g) = wordBits source)
    (hold : ∀ lane < 2, ∀ z < 64, w.oldWords g lane z = pairBits old lane z) :
    (∀ i < 128, w.residual shape g i = 0) ↔
      ∀ lane < 2, ∀ z < 64, w.committed shape.deltaView g (64 * lane + z) =
        boolF ((deltaWord (Family.store.pair h) old source lane).getLsbD z) := by
  let w' : ValueWitness F := { w with oldWords := fun _ => pairBits old }
  have same : ∀ i, w.residual shape g i = w'.residual shape g i := by
    intro i
    simp only [ValueWitness.residual, hu]
    rw [forward_store_congr _ _ hold i]
  simp only [same]
  exact residual_store_iff shape valid w' hu source old hsource rfl

end BinaryJoltQed.Piop.Straddle
