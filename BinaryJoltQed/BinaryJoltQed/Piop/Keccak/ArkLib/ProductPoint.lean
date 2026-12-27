import BinaryJoltQed.Piop.Keccak.Defs.Params

/-!
# The product point as Rust draws it

Rust draws the product point `s` of a layer up to four times. It keeps the first draw outside
the subfield of order `2 ^ 64`, and it rejects the proof when all four draws lie in it. The Lean
verifier instead draws `s` uniformly from `params.productPoints`, the field minus that subfield.

This file models the four draws and relates them to the uniform draw. All four draws fail with
probability `(|sub| / |F|) ^ 4`. Every point outside `sub` comes out with the same probability,
and no point inside `sub` comes out. So given success the point is uniform outside `sub`.

## Main results

* `fourDraw_fail`: the four draws all lie in `sub` with probability `(|sub| / |F|) ^ 4`.
* `fourDraw_equal`: any two points outside `sub` come out with the same probability.
* `fourDraw_uniform_productPoints`: the same for the product points, with `sub` their
  complement.
-/

namespace BinaryJoltQed.Piop.Keccak

open scoped ENNReal

variable {F : Type} [DecidableEq F]

/-- **Rust's draw of the product point.** It takes four field elements and keeps the first one
outside the set `sub`. It returns `none` when all four lie in `sub`, and the verifier then
rejects. In Rust `sub` is the subfield of order `2 ^ 64`. Rust draws a later element only when
it needs it. Drawing all four up front gives the same output distribution.
`crates/binary-jolt-keccak-gkr/src/transcript.rs:130`, `product_point` -/
def fourDraw (sub : Finset F) (draws : Fin 4 → F) : Option F :=
  (List.ofFn draws).find? fun x => decide (x ∉ sub)

/-- The draw fails exactly when all four draws lie in `sub`. -/
theorem fourDraw_eq_none (sub : Finset F) (draws : Fin 4 → F) :
    fourDraw sub draws = none ↔ ∀ i, draws i ∈ sub := by
  unfold fourDraw
  rw [List.find?_eq_none, List.forall_mem_ofFn_iff]
  simp

/-- A point that comes out lies outside `sub`. -/
theorem fourDraw_not_mem (sub : Finset F) {draws : Fin 4 → F} {s : F}
    (h : fourDraw sub draws = some s) : s ∉ sub := by
  simpa using List.find?_some h

/-- **Renaming the field.** Let the permutation `σ` map `sub` onto itself. Applying `σ` to the
four draws applies `σ` to the output. -/
theorem fourDraw_perm (sub : Finset F) (σ : Equiv.Perm F) (hσ : ∀ x, σ x ∈ sub ↔ x ∈ sub)
    (draws : Fin 4 → F) : fourDraw sub (σ ∘ draws) = (fourDraw sub draws).map σ := by
  unfold fourDraw
  rw [← List.map_ofFn, List.find?_map]
  congr 2
  funext x
  simp [hσ]

/-- **The chance that Rust rejects at a product point.** All four uniform draws lie in `sub`
with probability `(|sub| / |F|) ^ 4`. For the subfield of order `2 ^ 64` in the field of order
`2 ^ 128`, this is `2 ^ (-256)`.
`crates/binary-jolt-keccak-gkr/src/transcript.rs:126`, `PRODUCT_REDRAWS` -/
theorem fourDraw_fail [Fintype F] (sub : Finset F) :
    uniformProb Finset.univ (fun draws : Fin 4 → F => fourDraw sub draws = none) =
      ((sub.card : ℝ≥0∞) / (Fintype.card F : ℝ≥0∞)) ^ 4 := by
  have hcard : ∀ [DecidablePred fun draws : Fin 4 → F => fourDraw sub draws = none],
      (Finset.univ.filter fun draws : Fin 4 → F => fourDraw sub draws = none).card =
        sub.card ^ 4 := by
    intro _
    have e : (Finset.univ.filter fun draws : Fin 4 → F => fourDraw sub draws = none) =
        Fintype.piFinset fun _ => sub := by
      ext draws
      simp [fourDraw_eq_none, Fintype.mem_piFinset]
    rw [e, Fintype.card_piFinset]
    simp
  rw [uniformProb, Finset.filter_congr_decidable, hcard, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  push_cast
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow, ENNReal.inv_pow]

/-- Swapping two points outside `sub` maps `sub` onto itself. -/
theorem swap_mem_iff (sub : Finset F) {s t : F} (hs : s ∉ sub) (ht : t ∉ sub) (x : F) :
    Equiv.swap s t x ∈ sub ↔ x ∈ sub := by
  rcases eq_or_ne x s with rfl | hxs
  · simp [hs, ht]
  rcases eq_or_ne x t with rfl | hxt
  · simp [hs, ht]
  · rw [Equiv.swap_apply_of_ne_of_ne hxs hxt]

/-- **Every point outside `sub` is equally likely.** Two points `s` and `t` outside `sub` come
out of the four uniform draws with the same probability. Swapping `s` and `t` in every draw
maps the draws that give `s` one to one onto those that give `t`. -/
theorem fourDraw_equal [Fintype F] (sub : Finset F) {s t : F} (hs : s ∉ sub) (ht : t ∉ sub) :
    uniformProb Finset.univ (fun draws : Fin 4 → F => fourDraw sub draws = some s) =
      uniformProb Finset.univ (fun draws : Fin 4 → F => fourDraw sub draws = some t) := by
  have hσ := swap_mem_iff sub hs ht
  unfold uniformProb
  congr 2
  refine Finset.card_nbij' (fun d => Equiv.swap s t ∘ d) (fun d => Equiv.swap s t ∘ d)
    (fun d hd => ?_) (fun d hd => ?_) (fun d _ => ?_) (fun d _ => ?_)
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hd ⊢
    rw [fourDraw_perm sub _ hσ, hd]
    simp
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hd ⊢
    rw [fourDraw_perm sub _ hσ, hd]
    simp
  · funext i
    simp
  · funext i
    simp

/-- **Given success, the product point is uniform.** Let `sub` be the complement of the product
points. Then any two product points come out of the four draws with the same probability, and
no other point comes out (`fourDraw_not_mem`). So, given that the draw succeeds, its output is
uniform on `params.productPoints`, as the Lean verifier draws it.
`crates/binary-jolt-keccak-gkr/src/transcript.rs:130`, `product_point` -/
theorem fourDraw_uniform_productPoints [Fintype F] (points : Finset F) {s t : F} (hs : s ∈ points)
    (ht : t ∈ points) :
    uniformProb Finset.univ
        (fun draws : Fin 4 → F => fourDraw (Finset.univ \ points) draws = some s) =
      uniformProb Finset.univ
        (fun draws : Fin 4 → F => fourDraw (Finset.univ \ points) draws = some t) :=
  fourDraw_equal _ (by simpa using hs) (by simpa using ht)

end BinaryJoltQed.Piop.Keccak
