import BinaryJoltQed.Piop.Stages.PrefixBatchCert

/-!
# Example: prefix batches with an exit of one field and of two fields

Two prefix batches over the same polynomials: a native polynomial `N` in `e + t` variables and
a gathers' polynomial `G` in the `e` head variables, both of degree at most two in each variable,
the degree of the gathers in `router.slots`. The input claims are `(v_N, v_G)`.

* `oneFieldExit`: the exit message is `c_native` alone (`SentExit := F128`), the exit of a
  prefix batch whose exit shape has no memory.
* `twoFieldExit`: the exit message is `(c_native, c_mem)` (`SentExit := F128 × F128`), where
  `c_mem` claims the value `α M(r_h)` of a third polynomial `M` at the head point, weighted by the
  gathers' coefficient `α` as Rust weights each gather's memory share
  (`crates/binary-jolt-prover/src/stages/hosted.rs:624-643`); the output claims pass
  `c_mem` on.

In both, the prover sends `y = N(r)` after the tail, and the output claims say that `y = N(r)`
and that the residual is `α G(r_h)`.

## Main statements

* `oneFieldExit_cert`, `twoFieldExit_cert`: both are certified.
* `oneFieldExit_errBound`, `twoFieldExit_errBound`: both have the error `(1 + 2e + 2t) / |F|`;
  the second follows from the first, since the two batches have the same rounds and degrees.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages.Examples

open Interactive Interaction OracleComp
open Verifier.Transcript (F128)
open PrefixBatch (atHead)

variable {O : OracleBundle} {e t : ℕ} (N : O.Data → MvPolynomial (Fin (e + t)) F128)
  (G M : O.Data → MvPolynomial (Fin e) F128)

/-- The output claims of the examples: the batch point, `α`, the exit message, the sent value
`y` and the residual. -/
structure ExitOutput (e t : ℕ) (X : Type) where
  /-- The batch point `r = (r_h, r_t)`. -/
  point : Fin (e + t) → F128
  /-- The gathers' coefficient `α`. -/
  alpha : F128
  /-- The exit message. -/
  exit : X
  /-- The sent value `y`, which claims `N(r)`. -/
  value : F128
  /-- The residual `v_head − c_native`, which claims `α G(r_h)`. -/
  residual : F128

/-- The head point `r_h` of an output's batch point. -/
def ExitOutput.head {X : Type} (y : ExitOutput e t X) : Fin e → F128 :=
  fun j => y.point (Fin.castAdd t j)

theorem ExitOutput.head_mk {X : Type} (rh : Fin e → F128) (rt : Fin t → F128) (α : F128)
    (x : X) (v ρ : F128) : (ExitOutput.mk (Fin.append rh rt) α x v ρ).head = rh :=
  funext fun j => Fin.append_left rh rt j

/-- **The prefix batch with an exit of one field**, `c_native`. -/
def oneFieldExit : PrefixBatch O (F128 × F128) (ExitOutput e t F128) where
  exit := e
  tail := t
  degNat _ := 2
  degGath _ := 2
  degNat_pos _ := one_le_two
  SentExit := F128
  nativeClaim := id
  SentOut := F128
  natClaim x := x.1
  gathClaim x := x.2
  natTerm _ _ y := y
  makeOutput _ r _ α ex y ρ := ⟨r, α, ex, y, ρ⟩
  natSummand _ d := N d
  gathSummand _ d := G d
  honestExit _ r β _ d := β * Hosted.cubeSum (atHead r (N d))
  honestOut _ r d := MvPolynomial.eval r (N d)
  Pre x d := x.1 = Hosted.cubeSum (N d) ∧ x.2 = Hosted.cubeSum (G d)
  Post y d := y.value = MvPolynomial.eval y.point (N d) ∧
    y.residual = y.alpha * MvPolynomial.eval y.head (G d)

/-- **The prefix batch with an exit of two fields**, `(c_native, c_mem)`, where `c_mem` claims
`α M(r_h)`. -/
def twoFieldExit : PrefixBatch O (F128 × F128) (ExitOutput e t (F128 × F128)) where
  exit := e
  tail := t
  degNat _ := 2
  degGath _ := 2
  degNat_pos _ := one_le_two
  SentExit := F128 × F128
  nativeClaim := Prod.fst
  SentOut := F128
  natClaim x := x.1
  gathClaim x := x.2
  natTerm _ _ y := y
  makeOutput _ r _ α ex y ρ := ⟨r, α, ex, y, ρ⟩
  natSummand _ d := N d
  gathSummand _ d := G d
  honestExit _ r β α d := (β * Hosted.cubeSum (atHead r (N d)), α * MvPolynomial.eval r (M d))
  honestOut _ r d := MvPolynomial.eval r (N d)
  Pre x d := x.1 = Hosted.cubeSum (N d) ∧ x.2 = Hosted.cubeSum (G d)
  Post y d := y.value = MvPolynomial.eval y.point (N d) ∧
    y.residual = y.alpha * MvPolynomial.eval y.head (G d) ∧
    y.exit.2 = y.alpha * MvPolynomial.eval y.head (M d)

variable {N G M}

/-- **The prefix batch with a one-field exit is certified** when `N` and `G` have degree at most
two in each variable. -/
theorem oneFieldExit_cert (degN : ∀ d j, (N d).degreeOf j ≤ 2)
    (degG : ∀ d j, (G d).degreeOf j ≤ 2) : (oneFieldExit N G).stage.Cert :=
  PrefixBatch.stage_cert _
    { natDeg_le := fun _ d j => degN d j
      gathDeg_le := fun _ d j => degG d j
      claims_of_pre := fun _ _ pre => pre
      pre_of_claims := fun _ _ nat gath => ⟨nat, gath⟩
      honest_exit := fun _ _ _ _ _ _ => rfl
      honest_term := fun _ _ _ _ => rfl
      honest_post := fun _ d rh rt _ α _ =>
        ⟨rfl, congrArg (fun z => α * MvPolynomial.eval z (G d))
          (ExitOutput.head_mk rh rt _ _ _ _).symm⟩
      term_of_post := fun _ _ _ _ _ _ _ _ _ post => post.1
      residual_of_post := fun _ d rh rt _ α _ _ _ post => post.2.trans
        (congrArg (fun z => α * MvPolynomial.eval z (G d)) (ExitOutput.head_mk rh rt _ _ _ _)) }

/-- **The prefix batch with a two-field exit is certified** when `N` and `G` have degree at most
two in each variable. -/
theorem twoFieldExit_cert (degN : ∀ d j, (N d).degreeOf j ≤ 2)
    (degG : ∀ d j, (G d).degreeOf j ≤ 2) : (twoFieldExit N G M).stage.Cert :=
  PrefixBatch.stage_cert _
    { natDeg_le := fun _ d j => degN d j
      gathDeg_le := fun _ d j => degG d j
      claims_of_pre := fun _ _ pre => pre
      pre_of_claims := fun _ _ nat gath => ⟨nat, gath⟩
      honest_exit := fun _ _ _ _ _ _ => rfl
      honest_term := fun _ _ _ _ => rfl
      honest_post := fun _ d rh rt _ α _ =>
        ⟨rfl, congrArg (fun z => α * MvPolynomial.eval z (G d))
            (ExitOutput.head_mk rh rt _ _ _ _).symm,
          congrArg (fun z => α * MvPolynomial.eval z (M d))
            (ExitOutput.head_mk rh rt _ _ _ _).symm⟩
      term_of_post := fun _ _ _ _ _ _ _ _ _ post => post.1
      residual_of_post := fun _ d rh rt _ α _ _ _ post => post.2.1.trans
        (congrArg (fun z => α * MvPolynomial.eval z (G d)) (ExitOutput.head_mk rh rt _ _ _ _)) }

/-- **The one-field example has the closed-form error** `(1 + 2e + 2t) / |F|`. -/
theorem oneFieldExit_errBound :
    (oneFieldExit N G).stage.errBound = (1 + 2 * e + 2 * t) / Fintype.card F128 := by
  rw [PrefixBatch.stage_errBound]
  change (1 + ∑ _j : Fin e, ((max 2 2 : ℕ) : ENNReal) + ∑ _k : Fin t, ((2 : ℕ) : ENNReal)) /
    _ = _
  simp only [max_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat, mul_comm]

/-- **The two-field example has the same closed-form error** `(1 + 2e + 2t) / |F|`: its rounds
and degrees are those of the one-field example. -/
theorem twoFieldExit_errBound :
    (twoFieldExit N G M).stage.errBound = (1 + 2 * e + 2 * t) / Fintype.card F128 := by
  rw [PrefixBatch.stage_errBound]
  exact (PrefixBatch.stage_errBound (oneFieldExit N G)).symm.trans oneFieldExit_errBound

end BinaryJoltQed.Piop.Stages.Examples
