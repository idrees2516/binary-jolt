import BinaryJoltQed.Piop.Memory.Fold.Defs
import VCVio.OracleComp.Constructions.SampleableType.Measure

/-!
# The soundness bound of the column fold

If a prover reports column values that differ from the true ones, the fold usually exposes it.
Over a uniform column point, the 128 partials of the two value lists agree with probability at
most $1/q$, where $q = |\mathbb{F}_{2^{128}}|$. The image batch and the advice batch both use
this bound for their column draw.

## Main statements

* `uniform_coordinate`: one coordinate of a uniform vector is a uniform field element.
* `columnPartials_root`: different column values have the same partials at one $h$ at most.
* `columnPartials_agree_le`: a uniform column point makes them agree with probability at most
  $1/q$.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Memory.Fold

open scoped ENNReal
open OracleComp BinaryJoltQed.Verifier.Transcript

/-- **A fixed coordinate of a uniform vector is uniform.** For a uniform vector `point` of
length $n$, any event of its coordinate $j$ has the probability of that event for a uniform
field element. -/
theorem uniform_coordinate {n : ℕ} (j : Fin n) (event : F128 → Prop) :
    Pr{let point ← $ᵗ (Fin n → F128)}[event (point j)] = Pr{let b ← $ᵗ F128}[event b] := by
  let swap : ((Fin n → F128) × F128) ≃ (F128 × (Fin n → F128)) :=
    { toFun := fun x => (x.1 j, fun k => if k = j then x.2 else x.1 k)
      invFun := fun y => ((fun k => if k = j then y.1 else y.2 k), y.2 j)
      left_inv := by
        intro x
        refine Prod.ext (funext fun k => ?_) ?_
        · by_cases h : k = j <;> simp [h]
        · simp
      right_inv := by
        intro y
        refine Prod.ext ?_ (funext fun k => ?_)
        · simp
        · by_cases h : k = j <;> simp [h] }
  rw [← SampleableType.prEvent_uniformSample_fst (β := F128)
    (fun x : Fin n → F128 => event (x j))]
  exact (SampleableType.prEvent_uniformSample_equiv swap (fun x => event x.1)).trans
    (SampleableType.prEvent_uniformSample_fst event)

/-- **Different column values share their partials at one coordinate at most.** If the
column values `values` differ from `truth`, some field element `root` is the only possible $h$
at which their partials agree.

The proof picks a pair $i$ where the values differ. Partial $i$ differs by $a + h (a + b)$, for
the differences $a$ and $b$ of columns $i$ and $128 + i$. If $a + b \neq 0$, this vanishes only
at $h = -a / (a + b)$. Otherwise $a = b \neq 0$, and it never vanishes. -/
theorem columnPartials_root (values truth : Fin 256 → F128) (hne : values ≠ truth) :
    ∃ root : F128, ∀ h, columnPartials values h = columnPartials truth h → h = root := by
  obtain ⟨c, hc⟩ := Function.ne_iff.mp hne
  obtain ⟨i, hi⟩ : ∃ i : Fin 128, values (Fin.castAdd 128 i) ≠ truth (Fin.castAdd 128 i) ∨
      values (Fin.natAdd 128 i) ≠ truth (Fin.natAdd 128 i) :=
    Fin.addCases (motive := fun c : Fin (128 + 128) => values c ≠ truth c →
        ∃ i : Fin 128, values (Fin.castAdd 128 i) ≠ truth (Fin.castAdd 128 i) ∨
          values (Fin.natAdd 128 i) ≠ truth (Fin.natAdd 128 i))
      (fun i h => ⟨i, .inl h⟩) (fun i h => ⟨i, .inr h⟩) c hc
  set a := values (Fin.castAdd 128 i) - truth (Fin.castAdd 128 i) with ha
  set b := values (Fin.natAdd 128 i) - truth (Fin.natAdd 128 i) with hb
  have hdiff : ∀ h, columnPartials values h i - columnPartials truth h i = a + h * (a + b) := by
    intro h
    simp only [columnPartials, ha, hb]
    ring
  by_cases hab : a + b = 0
  · refine ⟨0, fun h heq => ?_⟩
    have hzero := hdiff h
    rw [heq, sub_self, hab, mul_zero, add_zero] at hzero
    have hbzero : b = 0 := by linear_combination hab + hzero
    exact (hi.elim (fun hv => hv (sub_eq_zero.mp hzero.symm)) fun hv =>
      hv (sub_eq_zero.mp hbzero)).elim
  · refine ⟨-a / (a + b), fun h heq => ?_⟩
    have hzero := hdiff h
    rw [heq, sub_self] at hzero
    rw [eq_div_iff hab]
    linear_combination -1 * hzero

/-- **The fold catches false column values.** If the reported values `values` differ from the
true values `truth`, their partials at a uniform column point agree with probability at most
$1/q$. Only the last coordinate of the point enters the fold.

The premise `hne` is needed: equal values always have equal partials. -/
theorem columnPartials_agree_le (values truth : Fin 256 → F128) (hne : values ≠ truth) :
    Pr{let point ← $ᵗ (Fin 8 → F128)}[columnPartials values (point 7) =
      columnPartials truth (point 7)] ≤ (Fintype.card F128 : ℝ≥0∞)⁻¹ := by
  rw [uniform_coordinate 7 (fun h => columnPartials values h = columnPartials truth h)]
  obtain ⟨root, hroot⟩ := columnPartials_root values truth hne
  exact (prEvent_mono _ _ (fun t => t = root) fun t ht => hroot t ht).trans
    (SampleableType.prEvent_uniformSample_eq_singleton root).le

end BinaryJoltQed.Piop.Memory.Fold
