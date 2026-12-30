import BinaryJoltQed.Piop.Stages.TableEval

/-!
# A cycle sum of products read at a field point

The fold of a lane router is a table on two integer parts, the slots of its source and of its
selector, that is itself a sum over cycles:
`Fold[s, h] = ∑_j E(j) · S[s, j] · G[h, j]`, with `E` the cycle weight, `S` the source table and
`G` the selector table. `router.slots` reads the fold at the source slots `u` and the selector
slots `v` of its slot point, and `router.cycles` checks the same value as the cycle sum of the
readings of `S` at `u` and `G` at `v`. This file proves that the two agree, once for every stage
that hands a fold from `router.slots` to `router.cycles` (the RV64I, Zicclsm and RV64IM routers).

## Main statements

* `twoPartValue_sum_mul`: a two-part table that is a cycle sum of products reads at `(u, v)` as the
  cycle sum of the product of the readings.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open BinaryJoltQed.Verifier.Transcript (F128)

/-- **A cycle sum of products reads as a cycle sum of readings**: a two-part table
`T[s, h] = ∑_j E(j) · S[s, j] · G[h, j]` reads at `(u, v)` as
`∑_j E(j) · S(u, j) · G(v, j)`, the cycle sum of the weighted product of the readings of the low
table at `u` and the high table at `v`. Rust opens each router fold at the source slots, then the
selector slots, of the slot point
(`crates/binary-jolt-verifier/src/stages/router/slots/lane.rs:117-131`). -/
theorem twoPartValue_sum_mul {m n T : ℕ} (u : Fin m → F128) (v : Fin n → F128)
    (E : Fin T → F128) (S : Fin (2 ^ m) → Fin T → F128) (G : Fin (2 ^ n) → Fin T → F128) :
    twoPartValue u v (fun s h => ∑ j, E j * (S s j * G h j)) =
      ∑ j, E j * mleAt u (fun s => S s j) * mleAt v (fun h => G h j) := by
  have expand (j : Fin T) : E j * mleAt u (fun s => S s j) * mleAt v (fun h => G h j) =
      ∑ s, ∑ h, eq u (bits s) * eq v (bits h) * (E j * (S s j * G h j)) := by
    simp only [mleAt]
    rw [mul_assoc (E j), Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [expand, twoPartValue, Finset.mul_sum]
  exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

end BinaryJoltQed.Piop.Stages
