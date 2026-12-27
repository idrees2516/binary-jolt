import BinaryJoltQed.Piop.Hosted.Defs.Summand

/-!
# The window of a member in a batch of Sum-checks

A batch of Sum-checks runs `n` rounds on one combined polynomial. A member of the batch is a
polynomial `f` in `ℓ ≤ n` variables, and its *window* says in which round each of its variables is
bound: an injective map `c` from its variables to the rounds. In the rounds outside the window the
member is *idle*. Its extension to all `n` rounds is

  `f̂(X) = (∏_{j ∉ window} (1 − X_j)) · f(X_{c(0)}, …, X_{c(ℓ−1)})`.

The *idle factor* `∏_{j ∉ window} (1 − X_j)` is `1` on the points of `{0,1}ⁿ` that are `0` outside
the window and `0` on all others, so `f̂` has the same sum over `{0,1}ⁿ` as `f` over `{0,1}^ℓ`. At
a point `r`, `f̂(r) = s(r) · f(r|_window)`, where `s(r) = ∏_{j ∉ window} (1 − r_j)` and `r|_window`
is the point `k ↦ r_{c(k)}`.

In the Lean, the batch has `n = rounds` rounds, and a window `w` has `ℓ = w.len` variables and
the map `c = w.coords`.

## Main definitions

* `MemberWindow`: the rounds in which a member's variables are bound.
* `MemberWindow.range`, `MemberWindow.full`: the window of consecutive rounds from an offset, and
  the window of all the rounds.
* `MemberWindow.point`, `MemberWindow.idle`, `MemberWindow.idleScale`: the member's point
  `r|_window`, its idle rounds, and the idle factor at `r`.
* `MemberWindow.embed`: the extension `f̂` of a member's polynomial to all rounds.

## Main statements

* `MemberWindow.idleScale_full`: a member on all the rounds has idle factor `1`.
* `MemberWindow.mem_idle_range`: the idle rounds of a window of consecutive rounds.
* `MemberWindow.eval_embed`: `f̂(r) = s(r) · f(r|_window)`.
* `MemberWindow.cubeSum_embed`: `f̂` and `f` have the same sum over the cube.
* `MemberWindow.degreeOf_embed_le`: `f̂` has degree at most the round's degree in each variable.

## References

* `crates/binary-jolt-verifier/src/stages/engine.rs::verify` (lines 748-753): the weight of each
  member, its coefficient times its idle factor.
* `upstream/crates/jolt-sumcheck/src/batch.rs::BatchPrelude::member_output_scales`, which
  `engine.rs::verify` calls at line 749: the idle factor of each member, `∏ (1 − r_j)` over the
  rounds outside its windows, computed by
  `upstream/crates/jolt-sumcheck/src/batch.rs::BatchMember::output_scale` (lines 103-120), with
  the idle rounds extended by zero, which gives the factor `1 − r_j` for each.
* `specs/stage-declarations.md`, "Windows and weights".
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Verifier.Transcript (F128)

/-- **The window of a member** in a batch of `rounds` rounds: the member has `len` variables, and
its variable `k` is bound in round `coords k`. Distinct variables are bound in distinct rounds.
Rounds are numbered in draw order: round `0` is drawn first, and round `j` binds the variable
`X_j` of the combined polynomial. -/
structure MemberWindow (rounds : ℕ) where
  /-- The number of variables of the member. -/
  len : ℕ
  /-- The round in which each variable is bound, in draw order from `0`. -/
  coords : Fin len → Fin rounds
  /-- Distinct variables are bound in distinct rounds. -/
  injective : Function.Injective coords

namespace MemberWindow

variable {rounds : ℕ} (w : MemberWindow rounds)

/-- The window of `len` consecutive rounds from round `offset`: variable `k` is bound in round
`offset + k`. This is a Rust window `(offset, len)`; a tail-aligned window of a hosted member has
`offset = rounds − len` (`specs/stage-declarations.md`, "Windows and weights"). The proof `fits`
that the window ends by the last round is arithmetic on the numbers: for numerals `by decide`
closes it, and `by omega` does for an expression such as `0 + n ≤ n + 1`. -/
def range (offset len : ℕ) (fits : offset + len ≤ rounds) : MemberWindow rounds where
  len := len
  coords k := ⟨offset + k, by omega⟩
  injective _ _ h := Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

/-- The window of all the rounds: the member's variable `k` is bound in round `k`. -/
def full : MemberWindow rounds where
  len := rounds
  coords k := k
  injective := Function.injective_id

/-- The member's point: the challenges of the rounds of its window, `r|_window`. -/
def point (r : Fin rounds → F128) : Fin w.len → F128 :=
  fun k => r (w.coords k)

/-- The rounds outside the window, in which the member is idle. -/
def idle : Finset (Fin rounds) :=
  Finset.univ \ Finset.univ.image w.coords

/-- **The idle factor at `r`**: `s(r) = ∏_{j ∉ window} (1 − r_j)`. -/
def idleScale (r : Fin rounds → F128) : F128 :=
  ∏ j ∈ w.idle, (1 - r j)

/-- **The extension of a member's polynomial to all rounds**:
`f̂(X) = ∏_{j ∉ window} (1 − X_j) · f(X|_window)`. -/
def embed (p : MvPolynomial (Fin w.len) F128) : MvPolynomial (Fin rounds) F128 :=
  (∏ j ∈ w.idle, (1 - MvPolynomial.X j)) * MvPolynomial.rename w.coords p

/-- Round `j` is idle exactly when no variable of the member is bound in it. -/
theorem mem_idle {j : Fin rounds} : j ∈ w.idle ↔ ∀ k, w.coords k ≠ j := by
  simp [idle]

/-- A member on all the rounds has no idle round, so its idle factor is `1`. -/
theorem idleScale_full (r : Fin rounds → F128) : (full : MemberWindow rounds).idleScale r = 1 :=
  Finset.prod_eq_one fun j hj => (full.mem_idle.mp hj j rfl).elim

/-- **The idle rounds of a window of consecutive rounds**: round `j` is idle in the window of
`len` rounds from `offset` exactly when it comes before the window or after it. -/
theorem mem_idle_range {offset len : ℕ} {fits : offset + len ≤ rounds} {j : Fin rounds} :
    j ∈ (range offset len fits).idle ↔ j.val < offset ∨ offset + len ≤ j.val := by
  rw [mem_idle]
  constructor
  · intro h
    by_contra! inside
    exact h (⟨j.val - offset, by omega⟩ : Fin len) (Fin.ext (by simp only [range]; omega))
  · intro outside k same
    have := congrArg Fin.val same
    simp only [range] at this
    omega

/-- The extension at `r` is the idle factor times the polynomial at the member's point. -/
theorem eval_embed (r : Fin rounds → F128) (p : MvPolynomial (Fin w.len) F128) :
    MvPolynomial.eval r (w.embed p) = w.idleScale r * MvPolynomial.eval (w.point r) p := by
  rw [embed, map_mul, MvPolynomial.eval_rename, map_prod]
  simp only [map_sub, map_one, MvPolynomial.eval_X]
  rfl

/-- **The extension has the member's sum**: the sum of `f̂` over `{0,1}ⁿ` is the sum of `f` over
`{0,1}^ℓ`, since the idle factor vanishes unless every idle coordinate is `0`. -/
theorem cubeSum_embed (p : MvPolynomial (Fin w.len) F128) :
    Hosted.cubeSum (w.embed p) = Hosted.cubeSum p := by
  classical
  let pad (u : Fin w.len → Fin 2) : Fin rounds → Fin 2 := Function.extend w.coords u 0
  have recover (u : Fin w.len → Fin 2) (k : Fin w.len) : pad u (w.coords k) = u k :=
    w.injective.extend_apply u 0 k
  have outside (u : Fin w.len → Fin 2) {j : Fin rounds} (hj : j ∈ w.idle) : pad u j = 0 :=
    Function.extend_apply' _ _ _ fun ⟨k, hk⟩ => (w.mem_idle.mp hj) k hk
  have inj : Function.Injective pad := fun u v h => funext fun k => by
    rw [← recover u k, h, recover]
  unfold Hosted.cubeSum
  simp only [eval_embed]
  symm
  refine Fintype.sum_of_injective pad inj _ _ (fun v notPad => ?_) fun u => ?_
  · obtain ⟨j, hj, one⟩ : ∃ j ∈ w.idle, v j = 1 := by
      by_contra! none
      refine notPad ⟨fun k => v (w.coords k), funext fun j => ?_⟩
      by_cases hj : j ∈ w.idle
      · rw [outside _ hj]
        have := none j hj
        revert this
        generalize v j = t
        fin_cases t <;> simp
      · obtain ⟨k, rfl⟩ : ∃ k, w.coords k = j := by simpa [mem_idle] using hj
        exact recover _ k
    rw [idleScale, Finset.prod_eq_zero hj (by simp [one]), zero_mul]
  · have scale : w.idleScale ((![0, 1] : Fin 2 → F128) ∘ pad u) = 1 :=
      Finset.prod_eq_one fun j hj => by simp [outside u hj]
    have at_point : w.point ((![0, 1] : Fin 2 → F128) ∘ pad u) = ![0, 1] ∘ u :=
      funext fun k => congrArg (![0, 1] : Fin 2 → F128) (recover u k)
    rw [scale, one_mul, at_point]

/-- **The degree of the extension.** If each variable `k` of the member has degree at most
`deg (coords k)`, and every round has degree at least one, then the extension has degree at most
`deg j` in every round `j`: one from the idle factor outside the window, the member's degree
inside it. -/
theorem degreeOf_embed_le (deg : Fin rounds → ℕ) (pos : ∀ j, 1 ≤ deg j)
    (p : MvPolynomial (Fin w.len) F128) (h : ∀ k, p.degreeOf k ≤ deg (w.coords k))
    (j : Fin rounds) : (w.embed p).degreeOf j ≤ deg j := by
  classical
  have idleDegree : (∏ i ∈ w.idle, (1 - MvPolynomial.X i : MvPolynomial (Fin rounds) F128)).degreeOf
      j ≤ if j ∈ w.idle then 1 else 0 := by
    refine (MvPolynomial.degreeOf_prod_le _ _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => MvPolynomial.degreeOf_sub_le j 1
      (MvPolynomial.X i)).trans ?_
    simp [MvPolynomial.degreeOf_X]
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  by_cases hj : j ∈ w.idle
  · have zero : (MvPolynomial.rename w.coords p).degreeOf j = 0 := by
      by_contra hne
      obtain ⟨k, -, hk⟩ := MvPolynomial.mem_vars_rename _ _
        (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mpr hne)
      exact (w.mem_idle.mp hj) k hk
    rw [zero, add_zero]
    exact (idleDegree.trans (by simp [hj])).trans (pos j)
  · obtain ⟨k, rfl⟩ : ∃ k, w.coords k = j := by simpa [mem_idle] using hj
    rw [MvPolynomial.degreeOf_rename_of_injective w.injective k,
      Nat.le_zero.mp (idleDegree.trans (by simp [hj])), zero_add]
    exact h k

end MemberWindow

end BinaryJoltQed.Piop.Stages
