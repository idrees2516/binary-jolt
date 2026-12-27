import BinaryJoltQed.Piop.Keccak.Chains.Proofs.PairedErrorBound

/-!
# The Keccak shared tick charged round by round

A shared tick batches a partner layer with a Keccak layer. Rust gives each batched round its own
degree: `ARITY + 1 = 5` while the partner layer runs, and `3` after it ends. The bound
`pairedTickBound` instead charges every round the largest degree. This file proves the finer
bound, round by round, and shows that it is at most the uniform one.

## Main statements

* `scheduledRounds_pathError_le_sum`: a run of batched rounds charges the sum of its degrees.
* `tick_pathError_le_rounds`: one shared tick, with each round charged its own degree.
* `sharedRoundDegree`, `sharedRoundsTotal`: Rust's degree of one round and their sum.
* `sum_tickSchedule_le_of_degrees`: a tick's round degrees against Rust's.
* `tick_pathError_le_pairedTickRoundsBound`: the closed bound of a tick with a Keccak-priced layer.
* `pairedTickRoundsBound`, `keccakTick_pathError_le_rounds`: the closed bound of a Keccak tick.
* `pairedTickRoundsBound_le_pairedTickBound`: the new bound is at most the uniform one.

The degrees are `Tick::shared_degrees` at `crates/binary-jolt-verifier/src/chains.rs:134`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak

open scoped ENNReal NNReal
open Interactive Interaction PFunctor FreeM Choreo
open BinaryJoltQed.Piop.Chains BinaryJoltQed.Piop.Hosted BinaryJoltQed.Verifier.Transcript
open BinaryJoltQed.Piop.Keccak.Concrete

variable {O : OracleBundle} {X Y : Type}

/-! ### Rounds charged one by one -/

/-- A sum of field shares is the field share of the sum of the counts. -/
theorem sum_fieldShare {n : ℕ} (count : Fin n → ℕ) :
    ∑ j, fieldShare F128 (count j) = fieldShare F128 (∑ j, count j) := by
  simp only [fieldShare, div_eq_mul_inv, Nat.cast_sum, Finset.sum_mul]

/-- **A run of batched rounds charges the sum of its degrees.** Along every execution, the
rounds charge at most `∑ j, schedule j / |F|`. Each round charges its own degree over `|F|`.
The loop counts the variables left, so round `j` is the loop's step `rounds - 1 - j`. -/
theorem scheduledRounds_pathError_le_sum {rounds : ℕ} (bound : ℕ) (schedule : Fin rounds → ℕ)
    (path : Path (scheduledSumcheckProtocolSpec bound (degreeLeftOf schedule) rounds)) :
    ∑ node ∈ challengeNodesOn oracleRoles
        (scheduledSumcheckProtocolSpec bound (degreeLeftOf schedule) rounds) path,
      scheduledRbrError bound (degreeLeftOf schedule) rounds node ≤
        ∑ j, fieldShare F128 (schedule j) := by
  have hcoe (d : ℕ) : (((d : ℝ≥0) / Fintype.card F128 : ℝ≥0) : ℝ≥0∞) = fieldShare F128 d := by
    rw [fieldShare, ENNReal.coe_div (by simp), ENNReal.coe_natCast, ENNReal.coe_natCast]
  refine (Choreo.sum_challengeNodesOn_repeatDownNodes_le rounds OracleProtocolSpec.done _ _
    (fun k => (((degreeLeftOf schedule k : ℝ≥0) / Fintype.card F128 : ℝ≥0) : ℝ≥0∞)) 0
    (fun k => (scheduledCodec bound (degreeLeftOf schedule k)).sum_challengeNodesOn_roundProtocolSpec_le _)
    (fun tail => by rcases tail with ⟨⟩; simp) path).trans_eq ?_
  rw [add_zero]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_
  rw [hcoe, degreeLeftOf, dite_eq_left_of_eq_true (eq_true k.isLt)]
  change _ = fieldShare F128 (schedule (Fin.rev k))
  congr 2
  ext
  rw [Fin.val_rev]
  show rounds - 1 - (k : ℕ) = rounds - ((k : ℕ) + 1)
  omega

/-- **The total along one shared tick, round by round.** Suppose that along every execution:
* the first layer's opening charges at most `openU`, and the second's at most `openV`;
* the first layer's closing charges at most `closeU`, and the second's at most `closeV`.

Then the tick charges at most `openU + openV + 1 / |F| + ∑ j, d_j / |F| + closeU + closeV`.
Here `d_j` is the degree of batched round `j` (`tickSchedule`). The term `1 / |F|` is the draw
of the two coefficients.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs:364` (`Tick::verify`, `alpha_b`, `alpha_k`) -/
theorem tick_pathError_le_rounds (u : Layer O X) (v : Layer O Y)
    {openU openV closeU closeV : ℝ≥0∞}
    (hopenU : ∀ path, ∑ node ∈ challengeNodesOn oracleRoles u.openSpec path,
      u.openError node ≤ openU)
    (hopenV : ∀ path, ∑ node ∈ challengeNodesOn oracleRoles v.openSpec path,
      v.openError node ≤ openV)
    (hcloseU : ∀ path, ∑ node ∈ challengeNodesOn oracleRoles u.closeSpec path,
      u.closeError node ≤ closeU)
    (hcloseV : ∀ path, ∑ node ∈ challengeNodesOn oracleRoles v.closeSpec path,
      v.closeError node ≤ closeV)
    (path : Path (tickSpec u v)) :
    ∑ node ∈ challengeNodesOn oracleRoles (tickSpec u v) path, tickError u v node ≤
      openU + openV + fieldShare F128 1 + ∑ j, fieldShare F128 (tickSchedule u v j) + closeU +
        closeV := by
  simp only [tickError, sum_challengeNodesOn_combineDraw, Finset.sum_const_zero, zero_add]
  refine (add_le_add (hopenU _) (add_le_add (hopenV _) (add_le_add
    (draw_pathError (Fin 2 → F128) _ _).le (add_le_add
      (scheduledRounds_pathError_le_sum _ _ _)
      (add_le_add (hcloseU _) (hcloseV _)))))).trans_eq ?_
  simp only [fieldShare, Nat.cast_one, one_div]
  ring

/-! ### Rust's degrees of a shared tick -/

/-- **The degree of round `round` of a shared tick**: `degree` while the partner layer runs, then
`3`. Rust's partner degree is `ARITY + 1 = 5`.
`crates/binary-jolt-verifier/src/chains.rs:134` (`Tick::shared_degrees`) -/
def sharedRoundDegree (partnerRounds degree round : ℕ) : ℕ :=
  if round < partnerRounds then degree else 3

/-- **The sum of the degrees of a shared tick.** The tick has as many rounds as the longer layer:
`max partnerRounds keccakRounds`. Round `j` has degree `sharedRoundDegree`.
`crates/binary-jolt-verifier/src/chains.rs:134` (`Tick::shared_degrees`) -/
def sharedRoundsTotal (partnerRounds keccakRounds degree : ℕ) : ℕ :=
  ∑ round ∈ Finset.range (max partnerRounds keccakRounds),
    sharedRoundDegree partnerRounds degree round

/-- A tick of `max R K` rounds, each of degree at most `max D 3`, has total degree at most
`max R K * max D 3`. -/
theorem sharedRoundsTotal_le (R K D : ℕ) :
    sharedRoundsTotal R K (max D 3) ≤ max R K * max D 3 := by
  refine (Finset.sum_le_card_nsmul _ _ (max D 3) fun round _ => ?_).trans_eq
    (by rw [Finset.card_range, smul_eq_mul])
  unfold sharedRoundDegree
  split_ifs
  exacts [le_rfl, le_max_right _ _]

/-! ### The Keccak tick, round by round -/

/-- **The cost of one shared tick of the Keccak stream, round by round.** The partner layer's
opening costs at most `opening` and its closing at most `closing`. It has at most `R` rounds,
each of degree at most `D`. The Keccak layer has `keccakRounds` rounds of degree three. The tick
then costs:
* `opening + closing` for the partner layer;
* `46 / (2 ^ 128 - 2 ^ 64)` for the Keccak product point;
* `1 / 2 ^ 128` for the two coefficients and `2 / 2 ^ 128` for `β`;
* `sharedRoundsTotal R keccakRounds (max D 3) / 2 ^ 128` for the batched rounds.

With Rust's partner degree `D = 5`, the rounds are charged as `Tick::shared_degrees` charges them.
`crates/binary-jolt-verifier/src/chains.rs:134` (`Tick::shared_degrees`) -/
def pairedTickRoundsBound (keccakRounds : ℕ) (opening closing : ℝ≥0∞) (R D : ℕ) : ℝ≥0∞ :=
  opening + ((46 : ℕ) : ℝ≥0∞) / (productPointCount : ℝ≥0∞) +
    ((1 + sharedRoundsTotal R keccakRounds (max D 3) + 2 : ℕ) : ℝ≥0∞) /
      ((2 ^ 128 : ℕ) : ℝ≥0∞) + closing

/-- **The round-by-round bound is at most the uniform one.** Every round's degree is at most
`max D 3`, so `pairedTickBound`, which charges each round that much, stays a valid bound. -/
theorem pairedTickRoundsBound_le_pairedTickBound (shape : Shape) (opening closing : ℝ≥0∞)
    (R D : ℕ) :
    pairedTickRoundsBound shape.layerRounds opening closing R D ≤
      pairedTickBound shape opening closing R D := by
  have h := sharedRoundsTotal_le R shape.layerRounds D
  rw [pairedTickRoundsBound, pairedTickBound]
  refine add_le_add (add_le_add le_rfl (ENNReal.div_le_div_right ?_ _)) le_rfl
  exact Nat.cast_le.mpr (Nat.add_le_add_right (Nat.add_le_add_left h 1) 2)

variable {shape : Shape} (params : Params F128) [SampleableType params.productPoints]

/-- **A tick's round degrees against Rust's.** The partner layer `u` has at most `R` rounds of
degree at most `D`. The layer `v` has at most `K` rounds of degree at most `3`, as a Keccak layer
has. Then the tick's degrees sum to at most `sharedRoundsTotal R K (max D 3)`.

Round `j < R` has degree at most `max D 3`. Round `j ≥ R` is past the partner's last round, so
the partner pads it with degree `1`, and the degree of `v` is at most `3`.
`crates/binary-jolt-verifier/src/chains.rs:134` (`Tick::shared_degrees`) -/
theorem sum_tickSchedule_le_of_degrees (u : Layer O X)
    (v : Layer O Y) {R D K : ℕ} (hrounds : u.rounds ≤ R) (hdegrees : ∀ j, u.degrees j ≤ D)
    (hvRounds : v.rounds ≤ K) (hvDegrees : ∀ j, v.degrees j ≤ 3) :
    ∑ j, tickSchedule u v j ≤ sharedRoundsTotal R K (max D 3) := by
  have hv (j : ℕ) : headDegree v.degrees j ≤ 3 :=
    (headDegree_le_max (D := 3) _ hvDegrees _).trans (by norm_num)
  have hround (j : ℕ) (hj : j < tickRounds u v) :
      tickSchedule u v ⟨j, hj⟩ ≤ sharedRoundDegree R (max D 3) j := by
    unfold tickSchedule sharedRoundDegree
    dsimp only
    split_ifs with hR
    · exact max_le ((headDegree_le_max _ hdegrees _).trans (max_le_max le_rfl (by norm_num)))
        ((hv _).trans (le_max_right _ _))
    · have hpad : headDegree u.degrees j = 1 := by
        unfold headDegree
        rw [dite_eq_right_of_eq_false (eq_false (by omega))]
      rw [hpad]
      exact max_le (by norm_num) (hv _)
  have hticks : tickRounds u v ≤ max R K := max_le_max hrounds hvRounds
  calc ∑ j, tickSchedule u v j
      ≤ ∑ j : Fin (tickRounds u v), sharedRoundDegree R (max D 3) j :=
        Finset.sum_le_sum fun j _ => hround j j.isLt
    _ = ∑ j ∈ Finset.range (tickRounds u v), sharedRoundDegree R (max D 3) j :=
        Fin.sum_univ_eq_sum_range (sharedRoundDegree R (max D 3)) _
    _ ≤ sharedRoundsTotal R K (max D 3) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono hticks)

/-- **A Keccak tick's round degrees are Rust's.** The partner layer has at most `R` rounds of
degree at most `D`, and the Keccak layer `layerRounds` rounds of degree three. Then the tick's
degrees sum to at most `sharedRoundsTotal R shape.layerRounds (max D 3)`. This is
`sum_tickSchedule_le_of_degrees` for the Keccak layer `k`. -/
theorem sum_tickSchedule_le (u : Layer (keccakTables shape F128) X) {R D : ℕ}
    (hrounds : u.rounds ≤ R) (hdegrees : ∀ j, u.degrees j ≤ D) (k : Fin shape.depth) :
    ∑ j, tickSchedule u (chainLayer params k) j ≤
      sharedRoundsTotal R shape.layerRounds (max D 3) :=
  sum_tickSchedule_le_of_degrees u (chainLayer params k) hrounds hdegrees le_rfl fun _ => le_rfl

/-- **The cost of one shared tick whose second layer is priced as a Keccak layer.** The partner
layer `u` has opening and closing costs at most `opening` and `closing`, at most `R` rounds, and
degrees at most `D`. The layer `v` costs what a Keccak layer with Rust's parameters costs:
* its opening at most `46 / (2 ^ 128 - 2 ^ 64)`, the draw of the product point;
* its closing at most `2 / 2 ^ 128`, the draw of `β`;
* at most `K` rounds, each of degree at most `3`.

Then the tick costs at most `pairedTickRoundsBound K opening closing R D`. Each batched round is
charged its own degree, as in Rust. A Keccak layer meets the premises on `v` on its own bundle
and on a larger one.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs:342` (`Tick::verify`),
`crates/binary-jolt-verifier/src/chains.rs:134` (`Tick::shared_degrees`) -/
theorem tick_pathError_le_pairedTickRoundsBound (u : Layer O X) (v : Layer O Y)
    {opening closing : ℝ≥0∞} {R D K : ℕ}
    (hopen : ∀ path, ∑ node ∈ challengeNodesOn oracleRoles u.openSpec path,
      u.openError node ≤ opening)
    (hclose : ∀ path, ∑ node ∈ challengeNodesOn oracleRoles u.closeSpec path,
      u.closeError node ≤ closing)
    (hrounds : u.rounds ≤ R) (hdegrees : ∀ j, u.degrees j ≤ D)
    (hvOpen : ∀ path, ∑ node ∈ challengeNodesOn oracleRoles v.openSpec path,
      v.openError node ≤ ((46 : ℕ) : ℝ≥0∞) / (productPointCount : ℝ≥0∞))
    (hvClose : ∀ path, ∑ node ∈ challengeNodesOn oracleRoles v.closeSpec path,
      v.closeError node ≤ fieldShare F128 2)
    (hvRounds : v.rounds ≤ K) (hvDegrees : ∀ j, v.degrees j ≤ 3) (path : Path (tickSpec u v)) :
    ∑ node ∈ challengeNodesOn oracleRoles (tickSpec u v) path, tickError u v node ≤
      pairedTickRoundsBound K opening closing R D := by
  refine (tick_pathError_le_rounds u v hopen hvOpen hclose hvClose path).trans ?_
  rw [sum_fieldShare]
  calc _ ≤ opening + ((46 : ℕ) : ℝ≥0∞) / (productPointCount : ℝ≥0∞) + fieldShare F128 1 +
        fieldShare F128 (sharedRoundsTotal R K (max D 3)) + closing + fieldShare F128 2 :=
      add_le_add (add_le_add (add_le_add le_rfl (ENNReal.div_le_div_right (Nat.cast_le.mpr
        (sum_tickSchedule_le_of_degrees u v hrounds hdegrees hvRounds hvDegrees)) _)) le_rfl)
        le_rfl
    _ = pairedTickRoundsBound K opening closing R D := by
      rw [fieldShare_ghash, fieldShare_ghash, fieldShare_ghash, pairedTickRoundsBound]
      simp only [div_eq_mul_inv]
      push_cast
      ring

/-- **The cost of one shared tick with a Keccak layer, round by round, with Rust's parameters.**
The partner layer `u` has opening and closing costs at most `opening` and `closing`, at most `R`
rounds, and degrees at most `D`. Then the tick with Keccak layer `k` costs at most
`pairedTickRoundsBound`. Each batched round is charged its own degree, as in Rust.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs:342` (`Tick::verify`),
`crates/binary-jolt-verifier/src/chains.rs:134` (`Tick::shared_degrees`) -/
theorem keccakTick_pathError_le_rounds (hparams : params = ghashParams)
    (u : Layer (keccakTables shape F128) X) {opening closing : ℝ≥0∞} {R D : ℕ}
    (hopen : ∀ path, ∑ node ∈ challengeNodesOn oracleRoles u.openSpec path,
      u.openError node ≤ opening)
    (hclose : ∀ path, ∑ node ∈ challengeNodesOn oracleRoles u.closeSpec path,
      u.closeError node ≤ closing)
    (hrounds : u.rounds ≤ R) (hdegrees : ∀ j, u.degrees j ≤ D) (k : Fin shape.depth)
    (path : Path (tickSpec u (chainLayer params k))) :
    ∑ node ∈ challengeNodesOn oracleRoles (tickSpec u (chainLayer params k)) path,
      tickError u (chainLayer params k) node ≤
        pairedTickRoundsBound shape.layerRounds opening closing R D := by
  subst hparams
  exact tick_pathError_le_pairedTickRoundsBound u (chainLayer ghashParams k) hopen hclose hrounds
    hdegrees (fun path => (messageDraw_pathError _ _ _ path).le.trans ghash_productError_le)
    (fun path => (draw_pathError _ _ path).le) le_rfl (fun _ => le_rfl) path

end BinaryJoltQed.Piop.Keccak
