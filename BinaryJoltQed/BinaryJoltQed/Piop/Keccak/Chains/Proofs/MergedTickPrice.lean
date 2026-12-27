import BinaryJoltQed.Piop.Chains.Proofs.MergedTickPath
import BinaryJoltQed.Piop.Keccak.Chains.Proofs.SplitOpening
import BinaryJoltQed.Piop.Keccak.Chains.Proofs.TickPrice

/-!
# The price of a Keccak shared tick with the merged draw

The tick `tick` charges the Keccak product point and the two coefficients on two nodes. The
merged tick (`Chains.mergedTick`) charges them on one node. This file bounds the merged tick's
error along every path by the same bounds as `tick`. So a later switch from `tick` to the merged
tick changes names, not bounds.

## Main statements

* `tickSumcheck_pathError_le`, `tickSumcheck_pathError_le_rounds`: the batched rounds, the
  reports and the closings, with one degree for every round or each round's own degree.
* `mergedTick_pathError_le`, `mergedTick_pathError_le_rounds`: the bounds of
  `tick_pathError_le` and `tick_pathError_le_rounds` for the merged tick.
* `keccakMergedTick_pathError_le`, `keccakMergedTick_pathError_le_rounds`: the bounds
  `pairedTickBound` and `pairedTickRoundsBound` for the merged tick with a Keccak layer.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak

open scoped ENNReal NNReal
open Interactive Interaction PFunctor FreeM Choreo
open BinaryJoltQed.Piop.Chains BinaryJoltQed.Piop.Hosted BinaryJoltQed.Verifier.Transcript
open BinaryJoltQed.Piop.Keccak.Concrete

variable {O : OracleBundle} {X Y : Type}

/-! ### The common tail -/

/-- **The batched rounds, the reports and the closings, at one degree.** Every round has degree
at most `D`, and the closings cost at most `closeU` and `closeV`. Then the tail of a tick
charges at most `tickRounds * D / |F| + closeU + closeV` along every path. -/
theorem tickSumcheck_pathError_le (u : Layer O X) (v : Layer O Y) {closeU closeV : ℝ≥0∞}
    {D : ℕ}
    (hcloseU : ∀ path, ∑ node ∈ challengeNodesOn oracleRoles u.closeSpec path,
      u.closeError node ≤ closeU)
    (hcloseV : ∀ path, ∑ node ∈ challengeNodesOn oracleRoles v.closeSpec path,
      v.closeError node ≤ closeV)
    (hdeg : ∀ j, tickSchedule u v j ≤ D) (path : Path (tickSumcheckSpec u v)) :
    ∑ node ∈ challengeNodesOn oracleRoles (tickSumcheckSpec u v) path, tickSumcheckError u v node ≤
      tickRounds u v * fieldShare F128 D + closeU + closeV := by
  simp only [tickSumcheckError, sum_challengeNodesOn_combineDraw, Finset.sum_const_zero, zero_add]
  exact (add_le_add (scheduledRounds_pathError_le _ _ _ hdeg _)
    (add_le_add (hcloseU _) (hcloseV _))).trans_eq (add_assoc _ _ _).symm

/-- **The batched rounds, the reports and the closings, round by round.** Round `j` is charged
its own degree $d_j/|\mathbb{F}|$, and the closings cost at most `closeU` and `closeV`. -/
theorem tickSumcheck_pathError_le_rounds (u : Layer O X) (v : Layer O Y)
    {closeU closeV : ℝ≥0∞}
    (hcloseU : ∀ path, ∑ node ∈ challengeNodesOn oracleRoles u.closeSpec path,
      u.closeError node ≤ closeU)
    (hcloseV : ∀ path, ∑ node ∈ challengeNodesOn oracleRoles v.closeSpec path,
      v.closeError node ≤ closeV)
    (path : Path (tickSumcheckSpec u v)) :
    ∑ node ∈ challengeNodesOn oracleRoles (tickSumcheckSpec u v) path, tickSumcheckError u v node ≤
      ∑ j, fieldShare F128 (tickSchedule u v j) + closeU + closeV := by
  simp only [tickSumcheckError, sum_challengeNodesOn_combineDraw, Finset.sum_const_zero, zero_add]
  exact (add_le_add (scheduledRounds_pathError_le_sum _ _ _)
    (add_le_add (hcloseU _) (hcloseV _))).trans_eq (add_assoc _ _ _).symm

/-- The coefficients' error $1/|\mathbb{F}|$ is the field share of one. -/
private theorem inv_card_eq_fieldShare_one :
    (Fintype.card F128 : ℝ≥0∞)⁻¹ = fieldShare F128 1 := by
  simp only [fieldShare, Nat.cast_one, one_div]

/-! ### The merged tick -/

/-- **The merged tick at one degree.** The bound is that of `tick_pathError_le`. The second
opening's bound `openV` must cover the body's bound `body` plus the point's error.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs:364` (`Tick::verify`, `alpha_b`, `alpha_k`) -/
theorem mergedTick_pathError_le (u : Layer O X) (v : Layer O Y) (w : SplitOpening O Y v.Claim)
    {openU body openV closeU closeV : ℝ≥0∞} {D : ℕ}
    (hopenU : ∀ path, ∑ node ∈ challengeNodesOn oracleRoles u.openSpec path,
      u.openError node ≤ openU)
    (hbody : ∀ path, ∑ node ∈ challengeNodesOn oracleRoles w.bodySpec path,
      w.bodyError node ≤ body)
    (hpoint : body + w.pointError ≤ openV)
    (hcloseU : ∀ path, ∑ node ∈ challengeNodesOn oracleRoles u.closeSpec path,
      u.closeError node ≤ closeU)
    (hcloseV : ∀ path, ∑ node ∈ challengeNodesOn oracleRoles v.closeSpec path,
      v.closeError node ≤ closeV)
    (hdeg : ∀ j, tickSchedule u v j ≤ D) (path : Path (mergedTickSpec u v w)) :
    ∑ node ∈ challengeNodesOn oracleRoles (mergedTickSpec u v w) path, mergedTickError u v w node ≤
      openU + openV + fieldShare F128 1 + tickRounds u v * fieldShare F128 D + closeU +
        closeV := by
  rw [mergedTick_pathError_eq, inv_card_eq_fieldShare_one]
  refine (add_le_add (add_le_add (add_le_add (hopenU _) (hbody _)) le_rfl)
    (tickSumcheck_pathError_le u v hcloseU hcloseV hdeg _)).trans ?_
  calc _ = openU + (body + w.pointError) + fieldShare F128 1 +
        tickRounds u v * fieldShare F128 D + closeU + closeV := by ring
    _ ≤ _ := add_le_add_left (add_le_add_left (add_le_add_left
      (add_le_add_left (add_le_add_right hpoint _) _) _) _) _

/-- **The merged tick, round by round.** The bound is that of `tick_pathError_le_rounds`. The
second opening's bound `openV` must cover the body's bound `body` plus the point's error.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs:364` (`Tick::verify`, `alpha_b`, `alpha_k`) -/
theorem mergedTick_pathError_le_rounds (u : Layer O X) (v : Layer O Y)
    (w : SplitOpening O Y v.Claim) {openU body openV closeU closeV : ℝ≥0∞}
    (hopenU : ∀ path, ∑ node ∈ challengeNodesOn oracleRoles u.openSpec path,
      u.openError node ≤ openU)
    (hbody : ∀ path, ∑ node ∈ challengeNodesOn oracleRoles w.bodySpec path,
      w.bodyError node ≤ body)
    (hpoint : body + w.pointError ≤ openV)
    (hcloseU : ∀ path, ∑ node ∈ challengeNodesOn oracleRoles u.closeSpec path,
      u.closeError node ≤ closeU)
    (hcloseV : ∀ path, ∑ node ∈ challengeNodesOn oracleRoles v.closeSpec path,
      v.closeError node ≤ closeV)
    (path : Path (mergedTickSpec u v w)) :
    ∑ node ∈ challengeNodesOn oracleRoles (mergedTickSpec u v w) path, mergedTickError u v w node ≤
      openU + openV + fieldShare F128 1 + ∑ j, fieldShare F128 (tickSchedule u v j) + closeU +
        closeV := by
  rw [mergedTick_pathError_eq, inv_card_eq_fieldShare_one]
  refine (add_le_add (add_le_add (add_le_add (hopenU _) (hbody _)) le_rfl)
    (tickSumcheck_pathError_le_rounds u v hcloseU hcloseV _)).trans ?_
  calc _ = openU + (body + w.pointError) + fieldShare F128 1 +
        ∑ j, fieldShare F128 (tickSchedule u v j) + closeU + closeV := by ring
    _ ≤ _ := add_le_add_left (add_le_add_left (add_le_add_left
      (add_le_add_left (add_le_add_right hpoint _) _) _) _) _

/-! ### The merged tick with a Keccak layer -/

variable {shape : Shape} (params : Params F128) [SampleableType params.productPoints]

/-- **The merged tick with a Keccak layer, with Rust's parameters.** The premises and the bound
are those of `keccakTick_pathError_le`. The partner layer `u` has opening and closing costs at
most `opening` and `closing`, at most `R` rounds, and degrees at most `D`.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs:342` (`Tick::verify`) -/
theorem keccakMergedTick_pathError_le (hparams : params = ghashParams)
    (u : Layer (keccakTables shape F128) X) {opening closing : ℝ≥0∞} {R D : ℕ}
    (hopen : ∀ path, ∑ node ∈ challengeNodesOn oracleRoles u.openSpec path,
      u.openError node ≤ opening)
    (hclose : ∀ path, ∑ node ∈ challengeNodesOn oracleRoles u.closeSpec path,
      u.closeError node ≤ closing)
    (hrounds : u.rounds ≤ R) (hdegrees : ∀ j, u.degrees j ≤ D) (k : Fin shape.depth)
    (path : Path (mergedTickSpec u (chainLayer params k) (layerSplitOpening params k))) :
    ∑ node ∈ challengeNodesOn oracleRoles
        (mergedTickSpec u (chainLayer params k) (layerSplitOpening params k)) path,
      mergedTickError u (chainLayer params k) (layerSplitOpening params k) node ≤
        pairedTickBound shape opening closing R D := by
  subst hparams
  have hdeg (j : Fin (tickRounds u (chainLayer ghashParams k))) :
      tickSchedule u (chainLayer ghashParams k) j ≤ max D 3 :=
    max_le ((headDegree_le_max _ hdegrees _).trans (max_le_max le_rfl (by norm_num)))
      ((headDegree_le_max (D := 3) _ (fun _ => le_rfl) _).trans
        (max_le (le_max_right _ _) (by omega)))
  have hticks : tickRounds u (chainLayer ghashParams k) ≤ max R shape.layerRounds :=
    max_le_max hrounds le_rfl
  refine (mergedTick_pathError_le u (chainLayer ghashParams k) (layerSplitOpening ghashParams k)
    (openV := ((46 : ℕ) : ℝ≥0∞) / (productPointCount : ℝ≥0∞))
    (closeV := fieldShare F128 2) hopen (fun path => (layerBody_pathError ghashParams _ path).le)
    ((zero_add _).trans_le ghash_productError_le) hclose
    (fun path => (draw_pathError _ _ path).le) hdeg path).trans ?_
  calc _ ≤ opening + ((46 : ℕ) : ℝ≥0∞) / (productPointCount : ℝ≥0∞) + fieldShare F128 1 +
        ((max R shape.layerRounds : ℕ) : ℝ≥0∞) * fieldShare F128 (max D 3) + closing +
        fieldShare F128 2 :=
      add_le_add (add_le_add (add_le_add le_rfl
        (mul_le_mul' (Nat.cast_le.mpr hticks) le_rfl)) le_rfl) le_rfl
    _ = pairedTickBound shape opening closing R D := by
      rw [fieldShare_ghash, fieldShare_ghash, fieldShare_ghash, pairedTickBound]
      simp only [div_eq_mul_inv]
      push_cast
      ring

/-- **The merged tick with a Keccak layer, round by round, with Rust's parameters.** The premises
and the bound are those of `keccakTick_pathError_le_rounds`. Each batched round is charged its
own degree, as in Rust.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs:342` (`Tick::verify`),
`crates/binary-jolt-verifier/src/chains.rs:134` (`Tick::shared_degrees`) -/
theorem keccakMergedTick_pathError_le_rounds (hparams : params = ghashParams)
    (u : Layer (keccakTables shape F128) X) {opening closing : ℝ≥0∞} {R D : ℕ}
    (hopen : ∀ path, ∑ node ∈ challengeNodesOn oracleRoles u.openSpec path,
      u.openError node ≤ opening)
    (hclose : ∀ path, ∑ node ∈ challengeNodesOn oracleRoles u.closeSpec path,
      u.closeError node ≤ closing)
    (hrounds : u.rounds ≤ R) (hdegrees : ∀ j, u.degrees j ≤ D) (k : Fin shape.depth)
    (path : Path (mergedTickSpec u (chainLayer params k) (layerSplitOpening params k))) :
    ∑ node ∈ challengeNodesOn oracleRoles
        (mergedTickSpec u (chainLayer params k) (layerSplitOpening params k)) path,
      mergedTickError u (chainLayer params k) (layerSplitOpening params k) node ≤
        pairedTickRoundsBound shape.layerRounds opening closing R D := by
  subst hparams
  refine (mergedTick_pathError_le_rounds u (chainLayer ghashParams k)
    (layerSplitOpening ghashParams k) (openV := ((46 : ℕ) : ℝ≥0∞) / (productPointCount : ℝ≥0∞))
    (closeV := fieldShare F128 2) hopen
    (fun path => (layerBody_pathError ghashParams _ path).le)
    ((zero_add _).trans_le ghash_productError_le) hclose
    (fun path => (draw_pathError _ _ path).le) path).trans ?_
  rw [sum_fieldShare]
  calc _ ≤ opening + ((46 : ℕ) : ℝ≥0∞) / (productPointCount : ℝ≥0∞) + fieldShare F128 1 +
        fieldShare F128 (sharedRoundsTotal R shape.layerRounds (max D 3)) + closing +
        fieldShare F128 2 :=
      add_le_add (add_le_add (add_le_add le_rfl (ENNReal.div_le_div_right
        (Nat.cast_le.mpr (sum_tickSchedule_le ghashParams u hrounds hdegrees k)) _)) le_rfl) le_rfl
    _ = pairedTickRoundsBound shape.layerRounds opening closing R D := by
      rw [fieldShare_ghash, fieldShare_ghash, fieldShare_ghash, pairedTickRoundsBound]
      simp only [div_eq_mul_inv]
      push_cast
      ring

end BinaryJoltQed.Piop.Keccak
