import BinaryJoltQed.Piop.Keccak.Proofs.AdaptiveFold
import BinaryJoltQed.Piop.Keccak.Proofs.PackedProduct
import BinaryJoltQed.Piop.Keccak.Proofs.Terminal
import BinaryJoltQed.Piop.Keccak.Defs.Layer
import BinaryJoltQed.Piop.Keccak.Proofs.Permutation
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination

/-!
# Completeness and soundness of one Keccak GKR layer

One layer of the Keccak GKR checks the product coefficients, draws `s`, runs the pack, segment
and position rounds, checks the terminal values and draws `β`. This file proves it complete and
sound. It needs two facts: the field has characteristic two, and the packing projects products
of embeddings to bitwise ANDs.

The pieces fit as follows.
* The packing facts turn the product check into the claim (`projectProduct_embedding`).
* The round facts say each round update evaluates the round polynomial (`eqRound_eq`,
  `cubicRound_eq`, `quadRound_eq`).
* `honestLayerProver` is the honest prover as an explicit term. `honestLayerProver_complete`
  shows that it makes the layer accept with a true next claim.
* `layer_round_bounds` bounds each challenge. `layer_sound` sums these bounds to `layerError`.
  `layer_rbr` in `BinaryJoltQed.Piop.Keccak.Proofs.Rounds` splits the error by challenge.

## Main statements

* `projectProduct_embedding`, `polyEval_embedding`: the packing in the field.
* `eqRound_eq`, `cubicRound_eq`, `quadRound_eq`: each round update evaluates the round
  polynomial.
* `honestLayerProver`, `honestLayerProver_complete`: the honest prover of one layer.
* `layer_round_bounds`, `layer_complete`, `layer_sound`: one layer.

The prover is `ProvingClaim::prove_layer`
(`crates/binary-jolt-keccak-gkr/src/backend.rs:404`). The verifier is `advance_layer`
(`crates/binary-jolt-keccak-gkr/src/verify.rs:383`).
-/

namespace BinaryJoltQed.Piop.Keccak

open scoped ENNReal

variable {F : Type} [Field F]

/-- In characteristic two, the projection of the product of two embeddings, read as field
elements, is the `mu`-weighted AND of the embedded bits
(`crates/binary-jolt-keccak-gkr/src/verify.rs::project_product`). -/
theorem projectProduct_embedding [CharP F 2] {rmfe : Rmfe} (hcorrect : rmfe.Correct)
    (mu : Fin 16 → F) (a b : Fin 16 → ZMod 2) :
    projectProduct rmfe mu
        (fun c => bitValue (Rmfe.polyMul (rmfe.embedding a) (rmfe.embedding b) c.val)) =
      ∑ i, mu i * bitValue (a i * b i) := by
  unfold projectProduct
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hcorrect.2 a b i, Rmfe.projectBit, bitValue_eq, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  split <;> simp [bitValue_eq, mul_comm]

/-- In characteristic two, the embedding of sixteen bits evaluated at `s` is the sum of the bits
weighted by `instanceWeights`. Any bit masks give this identity
(`crates/binary-jolt-keccak-gkr/src/verify.rs::instance_weights`). -/
theorem polyEval_embedding [CharP F 2] (rmfe : Rmfe) (a : Fin 16 → ZMod 2) (s : F) :
    polyEval (fun b : Fin rmfe.embedBits => (bitValue (rmfe.embedding a b.val) : F)) s =
      ∑ i, instanceWeights rmfe s i * bitValue (a i) := by
  unfold polyEval instanceWeights Rmfe.embedding
  simp only [bitValue_eq, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
  split <;> simp [mul_comm]

/-- In characteristic two, a pack round evaluates the quadratic round polynomial
`h0 + g0 · x + g1 · x ^ 2` when the claim is its `r`-weighted sum over the Boolean cube
(`crates/binary-jolt-keccak-gkr/src/transcript.rs::Transcript::sumcheck_round`). -/
theorem eqRound_eq [CharP F 2] (r h0 : F) (coefficients : Fin 2 → F) (x : F) :
    eqRound r coefficients x
        ((1 - r) * h0 + r * (h0 + coefficients 0 + coefficients 1)) =
      h0 + coefficients 0 * x + coefficients 1 * x ^ 2 := by
  simp only [eqRound]
  linear_combination r * (coefficients 0 + coefficients 1) * CharTwo.two_eq_zero (R := F)

/-- In characteristic two, a degree-three round evaluates the polynomial
`c0 + c1 · x + c2 · x ^ 2 + c3 · x ^ 3` when the claim is its sum over `0` and `1`
(`crates/binary-jolt-keccak-gkr/src/transcript.rs::Transcript::sumcheck_round`). -/
theorem cubicRound_eq [CharP F 2] (c0 c1 c2 c3 x : F) :
    cubicRound ![c0, c2, c3] x (c0 + (c0 + c1 + c2 + c3)) =
      c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 := by
  simp only [cubicRound, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  linear_combination (c0 + c2 + c3) * x * CharTwo.two_eq_zero (R := F)

/-- In characteristic two, a degree-two round evaluates the polynomial
`c0 + c1 · x + c2 · x ^ 2` when the claim is its sum over `0` and `1`
(`crates/binary-jolt-keccak-gkr/src/transcript.rs::Transcript::sumcheck_round`). -/
theorem quadRound_eq [CharP F 2] (c0 c1 c2 x : F) :
    quadRound ![c0, c2] x (c0 + (c0 + c1 + c2)) = c0 + c1 * x + c2 * x ^ 2 := by
  simp only [quadRound, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (c0 + c2) * x * CharTwo.two_eq_zero (R := F)

/-- **Each challenge of a layer has its round-by-round bound.** One challenge turns a false
relation into a true one with probability at most its share. The product point costs
`(productBits - 1) / |S|`. Each pack, segment and position round costs `3 / |F|`, and `β`
costs `2 / |F|`. The field has characteristic two and the packing is correct (`hcorrect`). -/
theorem layer_round_bounds [Fintype F] [DecidableEq F] [CharP F 2] (params : Params F)
    (hcorrect : params.rmfe.Correct) (shape : Shape) (step : Fin shape.depth) (before : States) :
    LayerRoundByRound params shape step before := by
  constructor
  · intro claim hf product
    obtain ⟨honest, check, start⟩ := honest_product params hcorrect step claim before
      (projectProduct_embedding hcorrect) (polyEval_embedding params.rmfe)
    refine coefficient_collision _ _ product honest ?_
    rintro s ⟨ok, eval⟩
    exact ⟨fun he => hf (check.mp (he ▸ ok)), eval.trans (start s).symm⟩
  · intro s point weights
    exact pack_error (shape := shape) ⟨params.rmfe, before, s, point, weights⟩
  · intro s point weights
    exact position_error (shape := shape) ⟨params.rmfe, before, s, point, weights⟩
  · intro s point weights
    exact beta_error (shape := shape) ⟨params.rmfe, before, s, point, weights⟩

/-- Bound a joint event by the probability of exceptional first draws and a uniform
bound for each remaining fiber. Either draw space may be empty. -/
private theorem product_bound {A B : Type} (s : Finset A) (t : Finset B)
    (event : A × B → Prop) (bad : A → Prop) {a b : ℝ≥0∞}
    (first : uniformProb s bad ≤ a)
    (rest : ∀ x, ¬bad x → uniformProb t (fun y => event (x, y)) ≤ b) :
    uniformProb (s ×ˢ t) event ≤ a + b := by
  classical
  by_cases hs : s.card = 0
  · simp [Finset.card_eq_zero.mp hs, uniformProb]
  by_cases ht : t.card = 0
  · simp [Finset.card_eq_zero.mp ht, uniformProb]
  have div (u : ℕ) (hu : u ≠ 0) (x y : ℝ≥0∞) :
      x / (u : ℝ≥0∞) ≤ y ↔ x ≤ y * u :=
    ENNReal.div_le_iff (Nat.cast_ne_zero.mpr hu) (ENNReal.natCast_ne_top _)
  rw [uniformProb, div _ hs] at first
  rw [uniformProb, div _ (by rw [Finset.card_product]; exact mul_ne_zero hs ht),
    Finset.card_product, Nat.cast_mul, Finset.natCast_card_filter, Finset.sum_product]
  calc
    _ ≤ ∑ x ∈ s, ((if bad x then (1 : ℝ≥0∞) else 0) * t.card + b * t.card) := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.sum_boole]
      by_cases hx : bad x
      · rw [ite_eq_left hx, one_mul]
        exact le_add_right (Nat.cast_le.mpr (Finset.card_filter_le _ _))
      · rw [ite_eq_right hx, zero_mul, zero_add]
        exact (div _ ht _ _).mp (rest x hx)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_boole, Finset.sum_const,
        nsmul_eq_mul, add_mul, ← mul_assoc a, mul_left_comm _ b]
      exact add_le_add (mul_le_mul_left first _) le_rfl

section Transcript

variable {shape : Shape} {bits : ℕ} (claim : Claim shape F) (prover : LayerProver shape F bits)
  (s : F) (r : Fin shape.yVars → F) (p : Fin localVars → F)

/-- The pack update as a function of the visible prefix and the fresh draw. -/
private def packUpdate (k : Fin shape.yVars) (prior : Fin shape.yVars → F) : F → F → F :=
  eqRound (claim.point k) (prover.packRound s k prior)

/-- The position update after all pack challenges have been revealed. -/
private def positionUpdate (k : Fin localVars) (prior : Fin localVars → F) : F → F → F :=
  cubicRound (prover.positionRound s r k prior)

/-- The verifier value where the two sum-checks meet. -/
private def afterPack : F :=
  foldRounds (fun k => packUpdate claim prover s k (prefixOf r k.val) (r k))
    (polyEval prover.product s)

/-- The verifier value entering the terminal check. -/
private def afterPosition : F :=
  foldRounds (fun k => positionUpdate prover s r k (prefixOf p k.val) (p k))
    (afterPack claim prover s r)

/-- Expose the two deterministic checks, keeping the two adaptive folds intact. -/
private theorem verify_layer_eq [DecidableEq F] (params : Params F) (step : Fin shape.depth)
    (strategy : LayerProver shape F params.rmfe.productBits) (beta : F) :
    verifyLayer params step claim (strategy.messages (s, r, p, beta)) (s, r, p, beta) =
      if checkProduct params.rmfe step claim strategy.product then
        if layerTerm claim.weights (∑ i, instanceWeights params.rmfe s i)
            (strategy.terminals s r p) p = afterPosition claim strategy s r p then
          some (nextClaim (instanceWeights params.rmfe s) r p beta (strategy.terminals s r p))
        else none
      else none := by
  rfl

end Transcript

/-- **The honest prover of a layer**, as an explicit term. It sends the packed product
(`packedProduct`), the honest pack and position round coefficients (`packCoeffs`,
`positionCoeffs`) and the three linear parts of the round at the final point. The claim is
`claim`, and `before` are the states before the round. Each message depends only on the
challenges drawn before it.
`crates/binary-jolt-keccak-gkr/src/backend.rs:404` (`ProvingClaim::prove_layer`) -/
noncomputable def honestLayerProver (params : Params F) {shape : Shape} (claim : Claim shape F)
    (before : States) : LayerProver shape F params.rmfe.productBits :=
  let frame (s : F) : LayerFrame shape F := ⟨params.rmfe, before, s, claim.point, claim.weights⟩
  ⟨packedProduct params.rmfe claim before, fun s k r => packCoeffs (frame s) k r,
    fun s r k p => positionCoeffs (frame s) r k p, fun s => (frame s).values⟩

/-- **The honest prover makes the layer accept against every challenge**, and the next claim
holds on the states before the round. The premise `hholds` says the claim holds on the states
after the round. The field has characteristic two and the packing is correct (`hcorrect`).
`crates/binary-jolt-keccak-gkr/src/backend.rs:404` (`ProvingClaim::prove_layer`) -/
theorem honestLayerProver_complete [DecidableEq F] [CharP F 2] (params : Params F)
    (hcorrect : params.rmfe.Correct) {shape : Shape} (step : Fin shape.depth)
    (claim : Claim shape F) (before : States)
    (hholds : claim.Holds (layerStates shape step.val before))
    (challenges : LayerChallenges shape F) :
    ∃ next, verifyLayer params step claim
        ((honestLayerProver params claim before).messages challenges) challenges = some next ∧
      next.Holds before := by
  have check := packedProduct_check (projectProduct_embedding hcorrect) step claim before
  have start := packedProduct_eval hcorrect (polyEval_embedding params.rmfe) claim before
  let frame (s : F) : LayerFrame shape F := ⟨params.rmfe, before, s, claim.point, claim.weights⟩
  let prover := honestLayerProver params claim before
  obtain ⟨s, r, p, beta⟩ := challenges
  have packed : (frame s).PackHolds shape.yVars r (afterPack claim prover s r) :=
    fold_complete (frame s).PackHolds (packUpdate claim prover s) _ (start s)
      (fun k r v hv => pack_step (frame s) k r v hv) r
  have localDone : (frame s).PositionHolds r localVars p (afterPosition claim prover s r p) :=
    fold_complete ((frame s).PositionHolds r) (positionUpdate prover s r) _
      ((pack_end _ _ _).mp packed) (fun k p v hv => position_step (frame s) r k p v hv) p
  have terminal : layerTerm claim.weights (∑ i, instanceWeights params.rmfe s i)
      ((honestLayerProver params claim before).terminals s r p) p =
        afterPosition claim (honestLayerProver params claim before) s r p :=
    ((position_end _ _ _ _).mp localDone).symm
  have accepted : checkProduct params.rmfe step claim
      (honestLayerProver params claim before).product := check.mpr hholds
  refine ⟨nextClaim (instanceWeights params.rmfe s) r p beta ((frame s).values r p), ?_,
    (nextClaim_iff (frame s) r p _ beta).mpr rfl⟩
  rw [verify_layer_eq, if_pos accepted, if_pos terminal]
  rfl

/-- An honest prover makes the layer accept against every challenge, and the next claim holds on
the states before the round. `honestLayerProver` is one. The field has characteristic two and
the packing is correct
(`crates/binary-jolt-keccak-gkr/src/backend.rs::ProvingClaim::prove_layer`). -/
theorem layer_complete [DecidableEq F] [CharP F 2] (params : Params F)
    (hcorrect : params.rmfe.Correct) {shape : Shape} (step : Fin shape.depth)
    (claim : Claim shape F) (before : States)
    (hholds : claim.Holds (layerStates shape step.val before)) :
    ∃ prover : LayerProver shape F params.rmfe.productBits,
      ∀ challenges : LayerChallenges shape F,
        ∃ next, verifyLayer params step claim (prover.messages challenges) challenges = some next ∧
          next.Holds before :=
  ⟨honestLayerProver params claim before,
    honestLayerProver_complete params hcorrect step claim before hholds⟩

/-- Suppose the claim about the states after the round is false. Then against challenges from
`layerSpace`, any adaptive prover gets an accepted true next claim with probability at most
`layerError`. The field has characteristic two and the packing is correct. This is the union of
the errors in `LayerRoundByRound`
(`crates/binary-jolt-keccak-gkr/src/verify.rs::VerificationClaim::advance_layer`). -/
theorem layer_sound [Fintype F] [DecidableEq F] [CharP F 2] (params : Params F)
    (hcorrect : params.rmfe.Correct) {shape : Shape} (step : Fin shape.depth)
    (claim : Claim shape F) (before : States)
    (prover : LayerProver shape F params.rmfe.productBits)
    (hfalse : ¬ claim.Holds (layerStates shape step.val before)) :
    uniformProb (layerSpace params shape)
        (fun challenges => ∃ next,
          verifyLayer params step claim (prover.messages challenges) challenges = some next ∧
            next.Holds before) ≤
      layerError params shape := by
  have bounds := layer_round_bounds params hcorrect shape step before
  let frame (s : F) : LayerFrame shape F := ⟨params.rmfe, before, s, claim.point, claim.weights⟩
  rw [layerSpace, layerError, Shape.layerRounds, Nat.mul_add, Nat.cast_add, Nat.cast_add,
    ENNReal.add_div, ENNReal.add_div, add_assoc, Nat.cast_ofNat]
  refine product_bound _ _ _ _ (bounds.product claim hfalse prover.product) ?_
  intro s hs
  by_cases ok : checkProduct params.rmfe step claim prover.product
  · have start : ¬ (frame s).PackHolds 0 0 (polyEval prover.product s) :=
      fun h => hs ⟨ok, h⟩
    have packBound := fold_error (frame s).PackHolds (packUpdate claim prover s) _ start
      (fun k r v h => bounds.packRound s claim.point claim.weights k r v h (prover.packRound s k r))
    refine product_bound _ _ _ _ packBound ?_
    intro r hr
    have positions : ¬ (frame s).PositionHolds r 0 0 (afterPack claim prover s r) :=
      fun h => hr ((pack_end _ _ _).mpr h)
    have positionBound := fold_error ((frame s).PositionHolds r) (positionUpdate prover s r) _
      positions (fun k p v h => bounds.positionRound s claim.point claim.weights r k p v h
        (prover.positionRound s r k p))
    refine product_bound _ _ _ _ positionBound ?_
    intro p hp
    by_cases terminal : layerTerm claim.weights (∑ i, instanceWeights params.rmfe s i)
        (prover.terminals s r p) p = afterPosition claim prover s r p
    · simp only [verify_layer_eq, ite_eq_left ok, ite_eq_left terminal, Option.some.injEq,
        exists_eq_left']
      exact bounds.beta s claim.point claim.weights r p _ _ hp terminal
    · simp [verify_layer_eq, terminal, uniformProb]
  · simp [verifyLayer, LayerProver.messages, ok, uniformProb]

end BinaryJoltQed.Piop.Keccak
