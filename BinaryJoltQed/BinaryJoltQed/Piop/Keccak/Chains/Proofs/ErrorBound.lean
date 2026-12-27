import BinaryJoltQed.Piop.Keccak.ArkLib.Sound.PathError
import BinaryJoltQed.Piop.Keccak.Chains.Proofs.Paired
import BinaryJoltQed.Piop.Keccak.Concrete.Params

/-!
# The errors of the Keccak chain layers as explicit numbers

Each challenge of a Keccak chain layer costs at most its degree over the size of its challenge
set. The field has `2 ^ 128` elements. The product point `s` is drawn from the
`2 ^ 128 - 2 ^ 64` elements outside the subfield of order `2 ^ 64`. With Rust's parameters:
* the product point `s` costs `46 / (2 ^ 128 - 2 ^ 64)`;
* each pack, segment and position round costs `3 / 2 ^ 128`;
* the draw `β` costs `2 / 2 ^ 128`.

Along one execution, a layer charges `s` once, `yVars + 11` rounds and `β` once. So the Keccak
stream run alone charges at most `depth` times `keccakLayerBound`.

## Main statements

* `chainLayer_ghash_errors`: the bound on each challenge of a Keccak chain layer.
* `keccakStream_alone_pathError_le`: the total along an execution of the stream run alone.
* `keccakStream_terms_le`: the total of the Keccak terms over the stream's layers.

The degrees and challenge sets are `challenge_policy` in
`crates/binary-jolt-keccak/src/schedule.rs:67`. The product point's degree `46` is at line 70.
Its challenge set `PRODUCT_CHALLENGE_SET`, the `2 ^ 128 - 2 ^ 64` elements, is at line 10. The
other draws use `FULL_CHALLENGE_SET` at line 9. A layer alone is
`VerificationClaim::verify_layer` in `crates/binary-jolt-keccak-gkr/src/verify.rs:374`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak

open scoped ENNReal
open Interactive Interaction PFunctor FreeM Choreo
open BinaryJoltQed.Piop.Chains BinaryJoltQed.Verifier.Transcript BinaryJoltQed.Piop.Keccak.Concrete

universe u

/-! ### A bound on every challenge of an appended protocol -/

/-- **One bound on every challenge of an appended protocol.** Suppose every challenge of the
first part and of each second part costs at most `bound`. Then so does every challenge of the
protocol that runs them in turn. `combineDraw` is the cost that the protocol charges. -/
theorem combineDraw_le {P : PFunctor.{u, 0}} (roles : PFunctor.Lens P rolePoly0)
    (bound : ℝ≥0∞) :
    (p₁ : FreeM P Unit) → (p₂ : Path p₁ → FreeM P Unit) →
    (ε₁ : ChallengeNode roles p₁ → ℝ≥0∞) →
    (ε₂ : (path : Path p₁) → ChallengeNode roles (p₂ path) → ℝ≥0∞) →
    (∀ c, ε₁ c ≤ bound) → (∀ path c, ε₂ path c ≤ bound) →
    ∀ c, combineDraw (m := fun _ => ℝ≥0∞) roles p₁ p₂ ε₁ ε₂ c ≤ bound
  | .pure _, _, _, _, _, h₂, c => h₂ ⟨⟩ c
  | .liftBind _ _, _, _, _, h₁, _, ⟨.inl x, h⟩ => h₁ ⟨.inl x, h⟩
  | .liftBind _ next, p₂, ε₁, ε₂, h₁, h₂, ⟨.inr ⟨b, c⟩, h⟩ =>
    combineDraw_le roles bound (next b) (fun path => p₂ ⟨b, path⟩)
      (fun c => ε₁ ⟨.inr ⟨b, c.val⟩, c.property⟩) (fun path => ε₂ ⟨b, path⟩)
      (fun _ => h₁ _) (fun path => h₂ _) ⟨c, h⟩

/-- **One bound on every challenge of a lone Keccak layer.** Suppose `bound` is at least the cost
of the product point, of a round of degree three and of `β`. Then every challenge of the layer
costs at most `bound`.
`crates/binary-jolt-keccak/src/schedule.rs:67` (`challenge_policy`) -/
theorem layerRoundError_le {F : Type} [Fintype F] (params : Params F) (shape : Shape)
    (bound : ℝ≥0∞)
    (hproduct : ((params.rmfe.productBits - 1 : ℕ) : ℝ≥0∞) /
      (params.productPoints.card : ℝ≥0∞) ≤ bound)
    (hround : fieldShare F 3 ≤ bound) (hbeta : fieldShare F 2 ≤ bound)
    (node : ChallengeNode oracleRoles (layerProtocolSpec params shape)) :
    layerRoundError params shape node ≤ bound := by
  unfold layerRoundError
  refine combineDraw_le _ _ _ _ _ _ (fun _ => hproduct) (fun _ => ?_) node
  refine combineDraw_le _ _ _ _ _ _ (fun _ => hround) (fun _ => ?_)
  exact combineDraw_le _ _ _ _ _ _ (fun _ => hround) (fun _ _ => hbeta)

/-! ### Rust's parameters -/

/-- **The number of product points Rust assumes**: `2 ^ 128 - 2 ^ 64`, the elements outside the
subfield of order `2 ^ 64`. Rust writes it as the limbs `[0, u64::MAX, 0, 0]`.
`crates/binary-jolt-keccak/src/schedule.rs:10` (`PRODUCT_CHALLENGE_SET`) -/
abbrev productPointCount : ℕ := 2 ^ 128 - 2 ^ 64

/-- The packing of Rust's parameters has `47` product coefficients, so the product polynomial
has degree `46`. Rust charges the product point that degree.
`crates/binary-jolt-keccak/src/schedule.rs:70` (`challenge_policy`) -/
theorem ghash_productBits : ghashParams.rmfe.productBits = 47 := rfl

/-- A uniform field element hits `count` given values with chance `count / 2 ^ 128`. -/
theorem fieldShare_ghash (count : ℕ) :
    fieldShare F128 count = (count : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) := by
  have card : Fintype.card F128 = 2 ^ 128 := field_card_eq_two_pow_128
  rw [fieldShare, card]

/-- **The cost of the product point with Rust's parameters** is at most
`46 / (2 ^ 128 - 2 ^ 64)`. The degree is `46`, and at least `2 ^ 128 - 2 ^ 64` points remain
(`productPoints_card`).
`crates/binary-jolt-keccak/src/schedule.rs:70` (`challenge_policy`) -/
theorem ghash_productError_le :
    ((ghashParams.rmfe.productBits - 1 : ℕ) : ℝ≥0∞) / (ghashParams.productPoints.card : ℝ≥0∞) ≤
      ((46 : ℕ) : ℝ≥0∞) / (productPointCount : ℝ≥0∞) :=
  ENNReal.div_le_div_left (Nat.cast_le.mpr productPoints_card) _

/-- A round or `β` costs at most what the product point costs: `d / 2 ^ 128` with `d ≤ 46` is
below `46 / (2 ^ 128 - 2 ^ 64)`. -/
theorem fieldShare_ghash_le_product {d : ℕ} (hd : d ≤ 46) :
    fieldShare F128 d ≤ ((46 : ℕ) : ℝ≥0∞) / (productPointCount : ℝ≥0∞) := by
  rw [fieldShare_ghash]
  exact ENNReal.div_le_div (Nat.cast_le.mpr hd) (Nat.cast_le.mpr (Nat.sub_le _ _))

variable {shape : Shape} (params : Params F128) [SampleableType params.productPoints]

/-- **The cost of each challenge of a Keccak chain layer, with Rust's parameters.**
* Run alone, every challenge costs at most `46 / (2 ^ 128 - 2 ^ 64)`. This is the product point's
  cost; a round costs `3 / 2 ^ 128` and `β` costs `2 / 2 ^ 128`, both less.
* In a tick, the opening's product point costs at most `46 / (2 ^ 128 - 2 ^ 64)`.
* In a tick, each of the layer's `yVars + 11` rounds has degree three, so the layer asks
  `3 / 2 ^ 128` of it.
* In a tick, the closing's `β` costs `2 / 2 ^ 128`.

Rust's degrees are `46` for the product point, `3` for pack, segment and position rounds and `2`
for `β`. The product point is drawn from `2 ^ 128 - 2 ^ 64` values and the others from `2 ^ 128`.
`crates/binary-jolt-keccak/src/schedule.rs:67` (`challenge_policy`),
`crates/binary-jolt-keccak/src/schedule.rs:9` (`FULL_CHALLENGE_SET`) -/
theorem chainLayer_ghash_errors (hparams : params = ghashParams) (k : Fin shape.depth) :
    (∀ node, (chainLayer params k).aloneError node ≤
        ((46 : ℕ) : ℝ≥0∞) / (productPointCount : ℝ≥0∞)) ∧
      (∀ node, (chainLayer params k).openError node ≤
        ((46 : ℕ) : ℝ≥0∞) / (productPointCount : ℝ≥0∞)) ∧
      (chainLayer params k).rounds = shape.layerRounds ∧
      (∀ j, fieldShare F128 ((chainLayer params k).degrees j) =
        ((3 : ℕ) : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) ∧
      ∀ node, (chainLayer params k).closeError node =
        ((2 : ℕ) : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) := by
  subst hparams
  exact ⟨layerRoundError_le ghashParams shape _ ghash_productError_le
      (fieldShare_ghash_le_product (by norm_num)) (fieldShare_ghash_le_product (by norm_num)),
    fun _ => ghash_productError_le, rfl, fun _ => fieldShare_ghash 3,
    fun _ => fieldShare_ghash 2⟩

/-! ### Totals over the stream -/

/-- **The total cost of one Keccak layer with Rust's parameters**: the product point
`46 / (2 ^ 128 - 2 ^ 64)`, plus `3 / 2 ^ 128` for each of the `layerRounds` rounds, plus
`2 / 2 ^ 128` for `β`. -/
def keccakLayerBound (shape : Shape) : ℝ≥0∞ :=
  ((46 : ℕ) : ℝ≥0∞) / (productPointCount : ℝ≥0∞) +
    ((3 * shape.layerRounds + 2 : ℕ) : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)

/-- With Rust's parameters, `layerError` is at most `keccakLayerBound`. -/
theorem layerError_ghash_le (shape : Shape) :
    layerError ghashParams shape ≤ keccakLayerBound shape := by
  have card : Fintype.card F128 = 2 ^ 128 := field_card_eq_two_pow_128
  rw [layerError, keccakLayerBound, card]
  exact add_le_add ghash_productError_le le_rfl

/-- **The total along a stream run alone.** Suppose that along every execution of each layer's
lone form the costs sum to at most `bound`. Then along every execution of the stream run alone
they sum to at most the number of layers times `bound`. -/
theorem aloneErrorRev_pathError_le {O : OracleBundle} {X : Type} (bound : ℝ≥0∞) :
    (us : List (Layer O X)) →
    (∀ u ∈ us, ∀ path, ∑ node ∈ challengeNodesOn oracleRoles u.aloneSpec path,
      u.aloneError node ≤ bound) →
    ∀ path, ∑ node ∈ challengeNodesOn oracleRoles (aloneSpecRev us) path,
      aloneErrorRev us node ≤ us.length * bound
  | [], _, _ => by simp [aloneErrorRev]
  | u :: us, h, path => by
    refine (sum_challengeNodesOn_combineDraw (roles := oracleRoles) (aloneSpecRev us)
      (fun _ => u.aloneSpec) (aloneErrorRev us) (fun _ => u.aloneError) path).trans_le ?_
    rw [List.length_cons, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add
      (aloneErrorRev_pathError_le bound us (fun v hv => h v (List.mem_cons.mpr (Or.inr hv))) _)
      (h u (List.mem_cons.mpr (Or.inl rfl)) _)

variable (hcorrect : params.rmfe.Correct)

/-- **The total along an execution of the Keccak stream run alone** is at most `depth` times
`layerError`. Each of the `depth` layers charges its product point once, `layerRounds` rounds
and `β` once.
`crates/binary-jolt-keccak-gkr/src/verify.rs:374` (`VerificationClaim::verify_layer`),
`crates/binary-jolt-verifier/src/stages/link/keccak/stream.rs:221` (`verify_reduction_stream`) -/
theorem keccakStream_alone_pathError_le
    (path : Path (chainsSpec (X := Unit) none (some (keccakStream params hcorrect (shape := shape))))) :
    ∑ node ∈ challengeNodesOn oracleRoles
        (chainsSpec (X := Unit) none (some (keccakStream params hcorrect (shape := shape)))) path,
      chainsError (X := Unit) none (some (keccakStream params hcorrect)) node ≤
        shape.depth * layerError params shape := by
  refine (aloneErrorRev_pathError_le (layerError params shape) _ (fun u hu path => ?_) path).trans_eq
    (by rw [List.length_reverse, keccakStream_length])
  rw [List.mem_reverse, keccakStream_layers] at hu
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hu
  exact layer_pathError_le params shape path

/-- **The total of the Keccak terms over the stream, with Rust's parameters.** Layer `k` asks
its opening's cost, `3 / 2 ^ 128` for each of its `layerRounds` rounds, and its closing's cost.
Over the `depth` layers these sum to at most `depth * keccakLayerBound`. In a tick the Sum-check
rounds are shared with the first stream, and each is charged the larger of the two degrees.
`crates/binary-jolt-keccak/src/schedule.rs:67` (`challenge_policy`) -/
theorem keccakStream_terms_le (hparams : params = ghashParams)
    (opening : (k : Fin shape.depth) → ChallengeNode oracleRoles (chainLayer params k).openSpec)
    (closing : (k : Fin shape.depth) → ChallengeNode oracleRoles (chainLayer params k).closeSpec) :
    ∑ k : Fin shape.depth, ((chainLayer params k).openError (opening k) +
        (chainLayer params k).rounds * fieldShare F128 3 +
        (chainLayer params k).closeError (closing k)) ≤
      shape.depth * keccakLayerBound shape := by
  refine (Finset.sum_le_card_nsmul _ _ (keccakLayerBound shape) fun k _ => ?_).trans_eq
    (by simp [nsmul_eq_mul])
  obtain ⟨_, hopen, hrounds, -, hclose⟩ := chainLayer_ghash_errors params hparams k
  rw [hrounds, hclose, fieldShare_ghash, keccakLayerBound, add_assoc]
  refine add_le_add (hopen _) (le_of_eq ?_)
  rw [← mul_div_assoc, ← ENNReal.add_div]
  congr 1
  push_cast
  ring

end BinaryJoltQed.Piop.Keccak
