import BinaryJoltQed.Piop.Straddle.Proofs.BitMap
import BinaryJoltQed.Piop.Straddle.Proofs.Equations

/-!
# The load residual on the bits it reads

A load's bit equation reads the two old words only on lanes 0 and 1 and below bit 64, the bits
of the 128-bit old pair. A witness that gathers the old words from the RAM history may hold
anything past those bits, so it need not be the bits of a pair as a function. The load equations
of `residual_load_iff` hold for such a witness as soon as its old words agree with the pair on
the bits that the equation reads. This is the load form of `residual_store_iff_of_agree`.

## Main results

* `forward_load_congr`: a load's equation depends only on the bits it reads.
* `residual_load_iff_of_agree`: the residual of a live load rank under that agreement.

## References

* `crates/binary-jolt-verifier/src/stages/reduce/ports/straddle/words.rs::result_word`: bit $z$
  of the result reads bit $8o + z$ of the old pair, or its sign bit.
-/

namespace BinaryJoltQed.Piop.Straddle

open BinaryJoltQed.Piop.Reduce.Ports (StraddlePair)

/-- **A load's equation reads lanes 0 and 1 below bit 64**: for a class of the load family, two
old-word tables that agree there give the same equation on every output bit. -/
theorem forward_load_congr {F : Type} [CommRing F] {pair : StraddlePair}
    (mem : pair ∈ Family.load.pairs) (S : ℕ → F) {M M' : ℕ → ℕ → F}
    (agree : ∀ lane < 2, ∀ z < 64, M lane z = M' lane z) (i : ℕ) :
    forward .load pair S M i = forward .load pair S M' i := by
  simp only [forward]
  split_ifs
  · congr 1
    cases hb : resultBit pair i with
    | none => rfl
    | some j =>
      have hj := resultBit_lt mem hb
      exact agree (j / 64) (by omega) (j % 64) (Nat.mod_lt _ (by norm_num))
  · rfl

variable {F : Type} [Field F] [CharP F 2]

/-- **The residual of a live load rank, on the bits it reads.** As `residual_load_iff`, when the
old words of the rank agree with the bits of `old` on lanes 0 and 1 below bit 64: the residual
vanishes on all 64 output bits exactly when `out` is the load result of the rank's class. -/
theorem residual_load_iff_of_agree (shape : ValueShape .load) (w : ValueWitness F) {g : ℕ}
    {h : Fin Family.load.flagCount} {j : ℕ} (hu : shape.census.unrank g = some (h, j))
    (out : BitVec 64) (old : BitVec 128)
    (hout : w.sources .rdOut (w.pointer g) = wordBits out)
    (hold : ∀ lane < 2, ∀ z < 64, w.oldWords g lane z = pairBits old lane z) :
    (∀ i < 64, w.residual shape g i = 0) ↔ out = resultWord (Family.load.pair h) old := by
  let w' : ValueWitness F := { w with oldWords := fun _ => pairBits old }
  have same : ∀ i, w.residual shape g i = w'.residual shape g i := by
    intro i
    simp only [ValueWitness.residual, hu]
    have mem : Family.load.pair h ∈ Family.load.pairs := List.get_mem _ _
    rw [forward_load_congr mem _ hold i]
  simp only [same]
  exact residual_load_iff shape w' hu out old hout rfl

end BinaryJoltQed.Piop.Straddle
