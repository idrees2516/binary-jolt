import BinaryJoltQed.Piop.Keccak.Chains.Proofs.ErrorBound

/-!
# The total error of the Keccak stream beside another stream

The chain runs two streams of layer sum-checks side by side. In Rust the first stream is the
integer exponent forest and the second is the Keccak GKR. Their last layers meet in the same
tick. The longer stream first runs its extra layers alone.

Along one execution, the chain's error `alignedErrorRev` charges:
* each layer run alone, its own total;
* each shared tick, both openings, `1 / |F|` for the two coefficients, `d_j / |F|` for each
  batched round `j`, and both closings.

Here `d_j` is the larger of the two layers' degrees in round `j` (`tickSchedule`).

This file sums these charges in three steps.
1. `tick_pathError_le` bounds one shared tick, given bounds on each layer's parts.
2. `alignedErrorRev_pathError_le_sum` sums over two lists: the extra layers alone, then the
   ticks, with a bound for each position. `alignedErrorRev_pathError_le` takes one bound for all.
3. `keccakPaired_pathError_le` specializes the second stream to the Keccak stream with Rust's
   parameters. The first stream is any stream whose layers have bounded costs, rounds and
   degrees. The result is `pairedChainBound`, a closed formula.

## Main statements

* `tick_pathError_le`: the total along one shared tick.
* `alignedPositionBound`, `alignedErrorRev_pathError_le_sum`: the total along two end-aligned
  lists of layers, position by position.
* `alignedErrorRev_pathError_le`: the same total with one bound for all positions.
* `pairedChainBound`, `keccakPaired_pathError_le`: the closed total of the paired chain.

The shared tick is `Tick::verify` in
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs:342`. It draws `alpha_b` and `alpha_k` at
lines 364 and 365, then runs the rounds of `Tick::shared_degrees`
(`crates/binary-jolt-verifier/src/chains.rs:134`). The two chains end together, as
`Chains::ticks` at `crates/binary-jolt-verifier/src/chains.rs:64` aligns them. The Keccak
degrees are `challenge_policy` in `crates/binary-jolt-keccak/src/schedule.rs:67`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak

open scoped ENNReal NNReal
open Interactive Interaction PFunctor FreeM Choreo
open BinaryJoltQed.Piop.Chains BinaryJoltQed.Piop.Hosted BinaryJoltQed.Verifier.Transcript
open BinaryJoltQed.Piop.Keccak.Concrete

variable {O : OracleBundle} {X Y : Type}

/-! ### One shared tick -/

/-- **A run of batched rounds with degrees at most `D`.** Along every execution, the rounds
charge at most `rounds * D / |F|` in total. Each round charges its own degree over `|F|`. -/
theorem scheduledRounds_pathError_le {rounds : ℕ} (bound D : ℕ) (schedule : Fin rounds → ℕ)
    (hD : ∀ j, schedule j ≤ D)
    (path : Path (scheduledSumcheckProtocolSpec bound (degreeLeftOf schedule) rounds)) :
    ∑ node ∈ challengeNodesOn oracleRoles
        (scheduledSumcheckProtocolSpec bound (degreeLeftOf schedule) rounds) path,
      scheduledRbrError bound (degreeLeftOf schedule) rounds node ≤
        rounds * fieldShare F128 D := by
  have hLeft (k : ℕ) : degreeLeftOf schedule k ≤ D := by
    unfold degreeLeftOf
    split_ifs
    exacts [hD _, Nat.zero_le _]
  have hcoe (d : ℕ) : (((d : ℝ≥0) / Fintype.card F128 : ℝ≥0) : ℝ≥0∞) = fieldShare F128 d := by
    rw [fieldShare, ENNReal.coe_div (by simp), ENNReal.coe_natCast, ENNReal.coe_natCast]
  refine (Choreo.sum_challengeNodesOn_repeatDownNodes_le rounds OracleProtocolSpec.done _ _
    (fun k => (((degreeLeftOf schedule k : ℝ≥0) / Fintype.card F128 : ℝ≥0) : ℝ≥0∞)) 0
    (fun k => (scheduledCodec bound (degreeLeftOf schedule k)).sum_challengeNodesOn_roundProtocolSpec_le _)
    (fun tail => by rcases tail with ⟨⟩; simp) path).trans ?_
  rw [add_zero]
  refine (Finset.sum_le_card_nsmul _ _ (fieldShare F128 D) fun k _ => ?_).trans_eq
    (by simp [nsmul_eq_mul])
  rw [hcoe]
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr (hLeft _)) _

/-- **The total along one shared tick.** Suppose that along every execution:
* the first layer's opening charges at most `openU`, and the second's at most `openV`;
* the first layer's closing charges at most `closeU`, and the second's at most `closeV`.

Suppose also that every batched round has degree at most `D`. Then the tick charges at most
`openU + openV + 1 / |F| + tickRounds * D / |F| + closeU + closeV`. The term `1 / |F|` is the
draw of the two coefficients. The reports draw nothing.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs:364` (`Tick::verify`, `alpha_b`, `alpha_k`) -/
theorem tick_pathError_le (u : Layer O X) (v : Layer O Y) {openU openV closeU closeV : ℝ≥0∞}
    {D : ℕ}
    (hopenU : ∀ path, ∑ node ∈ challengeNodesOn oracleRoles u.openSpec path,
      u.openError node ≤ openU)
    (hopenV : ∀ path, ∑ node ∈ challengeNodesOn oracleRoles v.openSpec path,
      v.openError node ≤ openV)
    (hcloseU : ∀ path, ∑ node ∈ challengeNodesOn oracleRoles u.closeSpec path,
      u.closeError node ≤ closeU)
    (hcloseV : ∀ path, ∑ node ∈ challengeNodesOn oracleRoles v.closeSpec path,
      v.closeError node ≤ closeV)
    (hdeg : ∀ j, tickSchedule u v j ≤ D) (path : Path (tickSpec u v)) :
    ∑ node ∈ challengeNodesOn oracleRoles (tickSpec u v) path, tickError u v node ≤
      openU + openV + fieldShare F128 1 + tickRounds u v * fieldShare F128 D + closeU +
        closeV := by
  simp only [tickError, sum_challengeNodesOn_combineDraw, Finset.sum_const_zero, zero_add]
  refine (add_le_add (hopenU _) (add_le_add (hopenV _) (add_le_add
    (draw_pathError (Fin 2 → F128) _ _).le (add_le_add
      (scheduledRounds_pathError_le _ _ _ hdeg _)
      (add_le_add (hcloseU _) (hcloseV _)))))).trans_eq ?_
  simp only [fieldShare, Nat.cast_one, one_div]
  ring

/-! ### Two end-aligned lists of layers, position by position -/

/-- A layer already in a reversed list keeps its position when a later layer joins. -/
theorem mem_zipIdx_reverse_cons_of_mem {α : Type*} {a : α} {l : List α} {x : α × ℕ}
    (h : x ∈ l.reverse.zipIdx) : x ∈ (a :: l).reverse.zipIdx := by
  rw [List.reverse_cons, List.zipIdx_append]
  exact List.mem_append_left _ h

/-- A layer that joins a reversed list sits at the last position in protocol order. -/
theorem mem_zipIdx_reverse_cons {α : Type*} (a : α) (l : List α) :
    (a, l.length) ∈ (a :: l).reverse.zipIdx := by
  rw [List.reverse_cons, List.zipIdx_append]
  simp

/-- A layer with a position in a list is in the list. -/
theorem mem_of_mem_zipIdx {α : Type*} {a : α} {i : ℕ} {l : List α} (h : (a, i) ∈ l.zipIdx) :
    a ∈ l := by
  obtain ⟨hi, ha⟩ := List.mem_zipIdx' h
  rw [ha]
  exact List.getElem_mem hi

/-- **The total along a stream run alone, layer by layer.** The list `us` is in reverse protocol
order. Suppose that along every execution the layer at position `i` in protocol order, run
alone, charges at most `bound i`. Then the stream run alone charges at most the sum of
`bound i` over its positions. -/
theorem aloneErrorRev_pathError_le_sum (bound : ℕ → ℝ≥0∞) :
    (us : List (Layer O X)) →
    (∀ u i, (u, i) ∈ us.reverse.zipIdx → ∀ path,
      ∑ node ∈ challengeNodesOn oracleRoles u.aloneSpec path, u.aloneError node ≤ bound i) →
    ∀ path, ∑ node ∈ challengeNodesOn oracleRoles (aloneSpecRev us) path,
      aloneErrorRev us node ≤ ∑ i ∈ Finset.range us.length, bound i
  | [], _, _ => by simp [aloneErrorRev]
  | u :: us, h, path => by
    refine (sum_challengeNodesOn_combineDraw (roles := oracleRoles) (aloneSpecRev us)
      (fun _ => u.aloneSpec) (aloneErrorRev us) (fun _ => u.aloneError) path).trans_le ?_
    rw [List.length_cons, Finset.sum_range_succ]
    exact add_le_add
      (aloneErrorRev_pathError_le_sum bound us
        (fun w i hw => h w i (mem_zipIdx_reverse_cons_of_mem hw)) _)
      (h u us.length (mem_zipIdx_reverse_cons u us) _)

/-- **The bound of two end-aligned chains, position by position.** The first chain has `m`
layers and the second `n`, numbered from `0` in protocol order. The chains end together. So:
* the first `m - n` layers of the first chain run alone, each at most `aloneU i`;
* the first `n - m` layers of the second chain run alone, each at most `aloneV j`;
* the `k`-th shared tick pairs layer `m - min m n + k` with layer `n - min m n + k`, at most
  `tickTotal` of those two positions.

`crates/binary-jolt-verifier/src/chains.rs:64` (`Chains::ticks`) -/
def alignedPositionBound (m n : ℕ) (aloneU aloneV : ℕ → ℝ≥0∞) (tickTotal : ℕ → ℕ → ℝ≥0∞) :
    ℝ≥0∞ :=
  ∑ i ∈ Finset.range (m - n), aloneU i + ∑ j ∈ Finset.range (n - m), aloneV j +
    ∑ k ∈ Finset.range (min m n), tickTotal (m - min m n + k) (n - min m n + k)

/-- Adding a last layer to both chains adds one last shared tick, of the two last layers. -/
theorem alignedPositionBound_succ_succ (m n : ℕ) (aloneU aloneV : ℕ → ℝ≥0∞)
    (tickTotal : ℕ → ℕ → ℝ≥0∞) :
    alignedPositionBound (m + 1) (n + 1) aloneU aloneV tickTotal =
      alignedPositionBound m n aloneU aloneV tickTotal + tickTotal m n := by
  rw [alignedPositionBound, alignedPositionBound, Nat.add_sub_add_right, Nat.add_sub_add_right,
    min_add_add_right, Finset.sum_range_succ]
  simp only [Nat.add_sub_add_right]
  rw [Nat.sub_add_cancel (min_le_left m n), Nat.sub_add_cancel (min_le_right m n)]
  ring

/-- **The total along two end-aligned lists of layers, position by position.** The lists `us`
and `vs` are in reverse protocol order. Suppose that along every execution:
* the first-list layer at position `i`, run alone, charges at most `aloneU i`;
* the second-list layer at position `j`, run alone, charges at most `aloneV j`;
* the shared tick of those two layers charges at most `tickTotal i j`.

Positions count in protocol order from `0`. Then the chain charges at most
`alignedPositionBound`. A bound per position lets each tick carry its own round count.
`crates/binary-jolt-verifier/src/chains.rs:64` (`Chains::ticks`) -/
theorem alignedErrorRev_pathError_le_sum (aloneU aloneV : ℕ → ℝ≥0∞)
    (tickTotal : ℕ → ℕ → ℝ≥0∞) :
    (us : List (Layer O X)) → (vs : List (Layer O Y)) →
    (∀ u i, (u, i) ∈ us.reverse.zipIdx → ∀ path,
      ∑ node ∈ challengeNodesOn oracleRoles u.aloneSpec path, u.aloneError node ≤ aloneU i) →
    (∀ v j, (v, j) ∈ vs.reverse.zipIdx → ∀ path,
      ∑ node ∈ challengeNodesOn oracleRoles v.aloneSpec path, v.aloneError node ≤ aloneV j) →
    (∀ u i, (u, i) ∈ us.reverse.zipIdx → ∀ v j, (v, j) ∈ vs.reverse.zipIdx → ∀ path,
      ∑ node ∈ challengeNodesOn oracleRoles (tickSpec u v) path, tickError u v node ≤
        tickTotal i j) →
    ∀ path, ∑ node ∈ challengeNodesOn oracleRoles (alignedSpecRev us vs) path,
      alignedErrorRev us vs node ≤
        alignedPositionBound us.length vs.length aloneU aloneV tickTotal
  | [], [], _, _, _, path =>
    (aloneErrorRev_pathError_le_sum aloneU ([] : List (Layer O X)) (by simp) path).trans
      (by simp [alignedPositionBound])
  | u :: us, [], hu, _, _, path =>
    (aloneErrorRev_pathError_le_sum aloneU (u :: us) hu path).trans
      (by simp [alignedPositionBound])
  | [], v :: vs, _, hv, _, path =>
    (aloneErrorRev_pathError_le_sum aloneV (v :: vs) hv path).trans
      (by simp [alignedPositionBound])
  | u :: us, v :: vs, hu, hv, ht, path => by
    refine (sum_challengeNodesOn_combineDraw (roles := oracleRoles) (alignedSpecRev us vs)
      (fun _ => tickSpec u v) (alignedErrorRev us vs) (fun _ => tickError u v) path).trans_le ?_
    rw [List.length_cons, List.length_cons, alignedPositionBound_succ_succ]
    exact add_le_add
      (alignedErrorRev_pathError_le_sum aloneU aloneV tickTotal us vs
        (fun w i hw => hu w i (mem_zipIdx_reverse_cons_of_mem hw))
        (fun w j hw => hv w j (mem_zipIdx_reverse_cons_of_mem hw))
        (fun w i hw z j hz => ht w i (mem_zipIdx_reverse_cons_of_mem hw) z j
          (mem_zipIdx_reverse_cons_of_mem hz)) _)
      (ht u us.length (mem_zipIdx_reverse_cons u us) v vs.length
        (mem_zipIdx_reverse_cons v vs) _)

/-! ### Two end-aligned lists of layers -/

/-- **The total along two end-aligned lists of layers.** Suppose that along every execution:
* each first-list layer run alone charges at most `aloneU`;
* each second-list layer run alone charges at most `aloneV`;
* each shared tick of a first-list and a second-list layer charges at most `tickTotal`.

Then the chain charges at most the extra layers alone plus `min m n` ticks. Here `m` and `n` are
the lengths of the two lists, and the extra layers are the `m - n` or `n - m` unmatched ones.
`crates/binary-jolt-verifier/src/chains.rs:64` (`Chains::ticks`) -/
theorem alignedErrorRev_pathError_le (aloneU aloneV tickTotal : ℝ≥0∞) :
    (us : List (Layer O X)) → (vs : List (Layer O Y)) →
    (∀ u ∈ us, ∀ path, ∑ node ∈ challengeNodesOn oracleRoles u.aloneSpec path,
      u.aloneError node ≤ aloneU) →
    (∀ v ∈ vs, ∀ path, ∑ node ∈ challengeNodesOn oracleRoles v.aloneSpec path,
      v.aloneError node ≤ aloneV) →
    (∀ u ∈ us, ∀ v ∈ vs, ∀ path, ∑ node ∈ challengeNodesOn oracleRoles (tickSpec u v) path,
      tickError u v node ≤ tickTotal) →
    ∀ path, ∑ node ∈ challengeNodesOn oracleRoles (alignedSpecRev us vs) path,
      alignedErrorRev us vs node ≤
        ((us.length - vs.length : ℕ) : ℝ≥0∞) * aloneU +
          ((vs.length - us.length : ℕ) : ℝ≥0∞) * aloneV +
          (min us.length vs.length : ℕ) * tickTotal := fun us vs hu hv ht path =>
  (alignedErrorRev_pathError_le_sum (fun _ => aloneU) (fun _ => aloneV) (fun _ _ => tickTotal)
    us vs (fun u _ h => hu u (List.mem_reverse.mp (mem_of_mem_zipIdx h)))
    (fun v _ h => hv v (List.mem_reverse.mp (mem_of_mem_zipIdx h)))
    (fun u _ hu' v _ hv' => ht u (List.mem_reverse.mp (mem_of_mem_zipIdx hu')) v
      (List.mem_reverse.mp (mem_of_mem_zipIdx hv'))) path).trans_eq
    (by simp [alignedPositionBound, Finset.sum_const, nsmul_eq_mul])

/-! ### The Keccak stream beside another stream -/

/-- A layer's degree in a tick round, padded to `1` after its last round, is at most `max D 1`
when all its degrees are at most `D`. -/
theorem headDegree_le_max {n D : ℕ} (degrees : Fin n → ℕ) (h : ∀ j, degrees j ≤ D) (j : ℕ) :
    headDegree degrees j ≤ max D 1 := by
  unfold headDegree
  split_ifs
  exacts [(h _).trans (le_max_left _ _), le_max_right _ _]

/-- **The cost of one shared tick of the Keccak stream beside another stream.** The partner
layer's opening costs at most `opening` and its closing at most `closing`. It has at most `R`
rounds, each of degree at most `D`. The Keccak layer has `layerRounds` rounds of degree three.
The tick then costs:
* `opening + closing` for the partner layer;
* `46 / (2 ^ 128 - 2 ^ 64)` for the Keccak product point;
* `1 / 2 ^ 128` for the two coefficients and `2 / 2 ^ 128` for `β`;
* `max D 3 / 2 ^ 128` for each of the `max R layerRounds` batched rounds.

This is a uniform upper bound. It charges every batched round the largest degree. Rust and the
ledger charge each round its own degree: `ARITY + 1` while the partner layer runs, then `3`
(`Tick::shared_degrees`, `sharedDegrees`). So this bound can charge the partner's degree after
the partner's rounds end. Compare single rounds with `sharedDegrees`, not with this bound.
`crates/binary-jolt-verifier/src/chains.rs:134` (`Tick::shared_degrees`) -/
def pairedTickBound (shape : Shape) (opening closing : ℝ≥0∞) (R D : ℕ) : ℝ≥0∞ :=
  opening + ((46 : ℕ) : ℝ≥0∞) / (productPointCount : ℝ≥0∞) +
    ((1 + max R shape.layerRounds * max D 3 + 2 : ℕ) : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) + closing

/-- **The closed total of the Keccak stream beside another stream.** The partner stream has `n`
layers, and the Keccak stream `depth`. The bound is:
* `n - depth` partner layers alone, each at most `alone`;
* `depth - n` Keccak layers alone, each at most `keccakLayerBound`;
* `min n depth` shared ticks, each at most `pairedTickBound`.

Every quantity is a number: the depth, the rounds per layer, the degrees and `2 ^ 128`. -/
def pairedChainBound (shape : Shape) (n : ℕ) (alone opening closing : ℝ≥0∞) (R D : ℕ) :
    ℝ≥0∞ :=
  ((n - shape.depth : ℕ) : ℝ≥0∞) * alone +
    ((shape.depth - n : ℕ) : ℝ≥0∞) * keccakLayerBound shape +
    (min n shape.depth : ℕ) * pairedTickBound shape opening closing R D

variable {shape : Shape} (params : Params F128) [SampleableType params.productPoints]
  (hcorrect : params.rmfe.Correct)

/-- **The cost of one shared tick with a Keccak layer, with Rust's parameters.** The partner
layer `u` has opening and closing costs at most `opening` and `closing`, at most `R` rounds, and
degrees at most `D`. Then the tick with Keccak layer `k` costs at most `pairedTickBound`.
`crates/binary-jolt-verifier/src/chains.rs:134` (`Tick::shared_degrees`) -/
theorem keccakTick_pathError_le (hparams : params = ghashParams)
    (u : Layer (keccakTables shape F128) X) {opening closing : ℝ≥0∞} {R D : ℕ}
    (hopen : ∀ path, ∑ node ∈ challengeNodesOn oracleRoles u.openSpec path,
      u.openError node ≤ opening)
    (hclose : ∀ path, ∑ node ∈ challengeNodesOn oracleRoles u.closeSpec path,
      u.closeError node ≤ closing)
    (hrounds : u.rounds ≤ R) (hdegrees : ∀ j, u.degrees j ≤ D) (k : Fin shape.depth)
    (path : Path (tickSpec u (chainLayer params k))) :
    ∑ node ∈ challengeNodesOn oracleRoles (tickSpec u (chainLayer params k)) path,
      tickError u (chainLayer params k) node ≤ pairedTickBound shape opening closing R D := by
  subst hparams
  have hdeg (j : Fin (tickRounds u (chainLayer ghashParams k))) :
      tickSchedule u (chainLayer ghashParams k) j ≤ max D 3 :=
    max_le ((headDegree_le_max _ hdegrees _).trans (max_le_max le_rfl (by norm_num)))
      ((headDegree_le_max (D := 3) _ (fun _ => le_rfl) _).trans
        (max_le (le_max_right _ _) (by omega)))
  have hticks : tickRounds u (chainLayer ghashParams k) ≤ max R shape.layerRounds :=
    max_le_max hrounds le_rfl
  refine (tick_pathError_le u (chainLayer ghashParams k)
    (openV := ((46 : ℕ) : ℝ≥0∞) / (productPointCount : ℝ≥0∞)) (closeV := fieldShare F128 2)
    hopen (fun path => (messageDraw_pathError _ _ _ path).le.trans ghash_productError_le) hclose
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

/-- **The total along an execution of the Keccak stream beside another stream, with Rust's
parameters.** The partner stream `first` has layers whose costs are bounded:
* run alone, at most `alone` along every execution;
* the opening at most `opening`, the closing at most `closing`;
* at most `R` rounds, each of degree at most `D`.

Then along every execution the chain's errors sum to at most `pairedChainBound`. Each shared tick
charges the larger of the two layers' degrees in each round, and `1 / 2 ^ 128` for the two
coefficients.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs:342` (`Tick::verify`),
`crates/binary-jolt-verifier/src/chains.rs:64` (`Chains::ticks`) -/
theorem keccakPaired_pathError_le (hparams : params = ghashParams)
    (first : LayerStream (keccakTables shape F128) X) {alone opening closing : ℝ≥0∞} {R D : ℕ}
    (halone : ∀ u ∈ first.layers, ∀ path,
      ∑ node ∈ challengeNodesOn oracleRoles u.aloneSpec path, u.aloneError node ≤ alone)
    (hopen : ∀ u ∈ first.layers, ∀ path,
      ∑ node ∈ challengeNodesOn oracleRoles u.openSpec path, u.openError node ≤ opening)
    (hclose : ∀ u ∈ first.layers, ∀ path,
      ∑ node ∈ challengeNodesOn oracleRoles u.closeSpec path, u.closeError node ≤ closing)
    (hrounds : ∀ u ∈ first.layers, u.rounds ≤ R)
    (hdegrees : ∀ u ∈ first.layers, ∀ j, u.degrees j ≤ D)
    (path : Path (chainsSpec (some first) (some (keccakStream params hcorrect)))) :
    ∑ node ∈ challengeNodesOn oracleRoles
        (chainsSpec (some first) (some (keccakStream params hcorrect))) path,
      chainsError (some first) (some (keccakStream params hcorrect)) node ≤
        pairedChainBound shape first.layers.length alone opening closing R D := by
  have hkeccak {v} (hv : v ∈ (keccakStream params hcorrect (shape := shape)).layers.reverse) :
      ∃ k, chainLayer params k = v := by
    rw [List.mem_reverse, keccakStream_layers] at hv
    exact List.mem_ofFn.mp hv
  refine (alignedErrorRev_pathError_le alone (keccakLayerBound shape)
    (pairedTickBound shape opening closing R D) first.layers.reverse
    (keccakStream params hcorrect).layers.reverse
    (fun u hu => halone u (List.mem_reverse.mp hu))
    (fun v hv path => by
      obtain ⟨k, rfl⟩ := hkeccak hv
      exact (layer_pathError_le params shape path).trans (hparams ▸ layerError_ghash_le shape))
    (fun u hu v hv path => by
      obtain ⟨k, rfl⟩ := hkeccak hv
      have hu := List.mem_reverse.mp hu
      exact keccakTick_pathError_le params hparams u (hopen u hu) (hclose u hu) (hrounds u hu)
        (hdegrees u hu) k path) path).trans_eq ?_
  rw [List.length_reverse, List.length_reverse, keccakStream_length, pairedChainBound]

end BinaryJoltQed.Piop.Keccak
