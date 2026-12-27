import BinaryJoltQed.Piop.Stages.ColFoldCert
import BinaryJoltQed.Piop.Stages.Static.Openings

/-!
# The static face draw and the static face check are certified

The draw of the column point of a face (`staticFaceDrawStage`, `Static/Openings.lean`) maps the
256 claimed columns to the 128 partials at `ρ_7`, a halving at `ρ_7`
(`columnPartials_eq_halve`). True columns give true partials at every `ρ_col`, and false columns
give true partials with probability at most `1 / |F|` (`prob_halve_eq_le`, with the challenge
read as coordinate 7 of a uniform `ρ_col`). The proof is that of the trace column point
(`colFoldStage_cert`, `ColFoldCert.lean`).

The check of a face claim (`staticFaceCheckStage`) queries the static oracle, which answers the
true partials. A true face claim passes it and a passed check makes the face claim true, so it
is certified with error zero, as the check of the trace claim is (`bitsClaimCheck_cert`,
`Piop/Stages/OpeningsCert.lean`).

## Main statements

* `staticFaceDrawStage_cert`, `staticFaceDrawStage_errBound`: the draw of the column point of a
  face is certified with error `1 / |F|`.
* `staticFaceCheckStage_cert`, `staticFaceCheckStage_errBound`: the check of a face claim is
  certified with error `0`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open BinaryJoltQed.Protocol BinaryJoltQed.Verifier BinaryJoltQed.Verifier.Transcript
open scoped ENNReal

variable {O : OracleBundle} {shape : StaticShape}

/-- **The face claim of `ρ_col` holds** exactly when the halving at `ρ_7` of the claimed columns
is that of the face's true columns at the row point. -/
private theorem holds_staticFaceClaimOf (staticOf : O.Data → StaticTable shape)
    {face : StaticFace} (x : StaticColumnsClaim shape face) (d : O.Data) (ρ : Fin 8 → F128) :
    (staticFaceClaimOf x ρ).Holds staticOf d ↔ ∀ i, halve (n := 7) (ρ 7) x.columns i =
      halve (n := 7) (ρ 7) (staticFaceColumns (staticOf d) face x.rowPoint) i := by
  simp only [StaticFaceClaim.Holds, staticFaceClaimOf, columnPartials_eq_halve]
  rfl

/-- **The draw of the column point of a face is certified.** True claimed columns give true
partials at every `ρ_col`. From a false claimed column, the partials at a uniform `ρ_col` are all
true with probability at most `1 / |F|`: they are the halving at `ρ_7`, and `ρ_7` is uniform. -/
theorem staticFaceDrawStage_cert (staticOf : O.Data → StaticTable shape) (face : StaticFace) :
    (staticFaceDrawStage staticOf face).Cert := by
  refine drawMapStage_cert (fun x d ρ pre => ?_) fun x d bad => ?_
  · refine (holds_staticFaceClaimOf staticOf x d ρ).mpr fun i => ?_
    rw [show x.columns = _ from funext pre]
  · have ne : x.columns ≠ staticFaceColumns (staticOf d) face x.rowPoint :=
      fun e => bad (congrFun e)
    have key := prob_halve_eq_le (V := Fin 8 → F128) (n := 7) (fun v => v 7)
      (fun a b t => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul])
      (fun v => ⟨fun _ => v, rfl⟩) ne
    exact (prEvent_mono _ _ _ fun ρ h => (holds_staticFaceClaimOf staticOf x d ρ).mp h).trans key

/-- **The error of the draw of the column point of a face** is `1 / |F|`. -/
theorem staticFaceDrawStage_errBound (staticOf : O.Data → StaticTable shape)
    (face : StaticFace) :
    (staticFaceDrawStage staticOf face).errBound = 1 / Fintype.card F128 :=
  (one_div _).symm

/-- **The check of a face claim is certified**: a true face claim passes it, since the oracle
answers the true partials, and a passed check makes the face claim true. It draws no
challenge. -/
theorem staticFaceCheckStage_cert {staticOf : O.Data → StaticTable shape}
    (oracle : StaticFaceOracle staticOf) (face : StaticFace) :
    (staticFaceCheckStage oracle face).Cert := by
  refine Stage.Cert.of_inputs (fun _ _ _ => rfl) (fun c d pre => ?_) (fun c d => ?_)
    fun _ => Finset.sum_const_zero.le
  · refine completeAt_finish (s := (staticFaceCheckStage oracle face).script c) rfl ?_ ?_
    · erw [eval_staticFaceCheck]
      simp only [List.all_cons, List.all_nil, Bool.and_true, decide_eq_true_eq]
      exact fun i => (pre i).symm
    · erw [eval_staticFaceCheck]
      exact ⟨rfl, trivial⟩
  · refine soundAt_done fun accept _ => ?_
    erw [eval_staticFaceCheck] at accept
    have h := accept _ (List.mem_singleton.mpr rfl)
    simp only [decide_eq_true_eq] at h
    exact fun i => (h i).symm

/-- **The error of the check of a face claim** is zero. -/
theorem staticFaceCheckStage_errBound {staticOf : O.Data → StaticTable shape}
    (oracle : StaticFaceOracle staticOf) (face : StaticFace) :
    (staticFaceCheckStage oracle face).errBound = 0 :=
  rfl

end BinaryJoltQed.Piop.Stages
