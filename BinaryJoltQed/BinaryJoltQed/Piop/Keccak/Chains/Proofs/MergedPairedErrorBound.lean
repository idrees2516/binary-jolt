import BinaryJoltQed.Piop.Keccak.Chains.Proofs.MergedTickPrice
import BinaryJoltQed.Piop.Keccak.Chains.Proofs.SplitStream
import BinaryJoltQed.Piop.Keccak.Chains.WidenSplit

/-!
# The total error of the chain with merged ticks

The chain with merged ticks (`Chains.mergedChains`) charges each shared tick as `mergedTickError`.
The merged draw of the second layer's point and the two coefficients sits on one node. It costs
`pointError + 1/|F|`. This file restates the totals of `PairedErrorBound.lean` for that chain. The
bounds are the same, since a merged tick costs at most what `tick` costs (`MergedTickPrice.lean`).

## Main statements

* `mergedAlignedErrorRev_pathError_le_sum`, `mergedAlignedErrorRev_pathError_le`: the total
  along two end-aligned lists, position by position or with one bound for all.
* `mergedTick_pathError_le_pairedTickRoundsBound`: one merged tick whose second layer is priced
  as a Keccak layer.
* `keccakMergedPaired_pathError_le`: the closed total `pairedChainBound` of the Keccak stream
  beside another stream.
* `keccakSplitStream_alone_pathError_le`: the total of the Keccak stream alone.
* `widenedMergedTick_pathError_le_rounds`: one merged tick with a Keccak split layer moved to a
  larger bundle.

The shared tick is `Tick::verify` in `crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs:342`.
It draws the product point and then `alpha_b` and `alpha_k` at lines 364 and 365, with no message
between. The chains end together, as `Chains::ticks` at
`crates/binary-jolt-verifier/src/chains.rs:64` aligns them.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak

open scoped ENNReal NNReal
open Interactive Interaction PFunctor FreeM Choreo
open BinaryJoltQed.Piop.Chains BinaryJoltQed.Piop.Hosted BinaryJoltQed.Verifier.Transcript
open BinaryJoltQed.Piop.Keccak.Concrete

variable {O : OracleBundle} {X Y : Type}

/-! ### Two end-aligned lists with merged ticks -/

/-- A position of a mapped reversed list is a position of the reversed list. -/
theorem exists_mem_zipIdx_reverse_of_map {α β : Type*} {f : α → β} {l : List α} {w : β}
    {j : ℕ} (h : (w, j) ∈ (l.map f).reverse.zipIdx) :
    ∃ v, (v, j) ∈ l.reverse.zipIdx ∧ f v = w := by
  have e : (l.map f).reverse = l.reverse.map f := by simp
  rw [e, List.zipIdx_map, List.mem_map] at h
  obtain ⟨⟨v, i⟩, hv, he⟩ := h
  simp only [Prod.map, id, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨v, hv, rfl⟩

/-- **The total along two end-aligned lists with merged ticks, position by position.** The lists
`us` and `vs` are in reverse protocol order. Suppose that along every execution:
* the first-list layer at position `i`, run alone, charges at most `aloneU i`;
* the second-list layer at position `j`, run alone, charges at most `aloneV j`;
* the merged tick of those two layers charges at most `tickTotal i j`.

Positions count in protocol order from `0`. Then the chain charges at most
`alignedPositionBound`, as in `alignedErrorRev_pathError_le_sum`.
`crates/binary-jolt-verifier/src/chains.rs:64` (`Chains::ticks`) -/
theorem mergedAlignedErrorRev_pathError_le_sum (aloneU aloneV : ℕ → ℝ≥0∞)
    (tickTotal : ℕ → ℕ → ℝ≥0∞) :
    (us : List (Layer O X)) → (vs : List (SplitLayer O Y)) →
    (∀ u i, (u, i) ∈ us.reverse.zipIdx → ∀ path,
      ∑ node ∈ challengeNodesOn oracleRoles u.aloneSpec path, u.aloneError node ≤ aloneU i) →
    (∀ v j, (v, j) ∈ vs.reverse.zipIdx → ∀ path,
      ∑ node ∈ challengeNodesOn oracleRoles v.layer.aloneSpec path, v.layer.aloneError node ≤
        aloneV j) →
    (∀ u i, (u, i) ∈ us.reverse.zipIdx → ∀ v j, (v, j) ∈ vs.reverse.zipIdx → ∀ path,
      ∑ node ∈ challengeNodesOn oracleRoles (mergedTickSpec u v.layer v.split) path,
        mergedTickError u v.layer v.split node ≤ tickTotal i j) →
    ∀ path, ∑ node ∈ challengeNodesOn oracleRoles (mergedAlignedSpecRev us vs) path,
      mergedAlignedErrorRev us vs node ≤
        alignedPositionBound us.length vs.length aloneU aloneV tickTotal
  | [], [], _, _, _, path =>
    (aloneErrorRev_pathError_le_sum aloneU ([] : List (Layer O X)) (by simp) path).trans
      (by simp [alignedPositionBound])
  | u :: us, [], hu, _, _, path =>
    (aloneErrorRev_pathError_le_sum aloneU (u :: us) hu path).trans
      (by simp [alignedPositionBound])
  | [], v :: vs, _, hv, _, path =>
    (aloneErrorRev_pathError_le_sum aloneV ((v :: vs).map SplitLayer.layer)
      (fun w j hw => by
        obtain ⟨z, hz, rfl⟩ := exists_mem_zipIdx_reverse_of_map hw
        exact hv z j hz) path).trans
      (by simp [alignedPositionBound])
  | u :: us, v :: vs, hu, hv, ht, path => by
    refine (sum_challengeNodesOn_combineDraw (roles := oracleRoles) (mergedAlignedSpecRev us vs)
      (fun _ => mergedTickSpec u v.layer v.split) (mergedAlignedErrorRev us vs)
      (fun _ => mergedTickError u v.layer v.split) path).trans_le ?_
    rw [List.length_cons, List.length_cons, alignedPositionBound_succ_succ]
    exact add_le_add
      (mergedAlignedErrorRev_pathError_le_sum aloneU aloneV tickTotal us vs
        (fun w i hw => hu w i (mem_zipIdx_reverse_cons_of_mem hw))
        (fun w j hw => hv w j (mem_zipIdx_reverse_cons_of_mem hw))
        (fun w i hw z j hz => ht w i (mem_zipIdx_reverse_cons_of_mem hw) z j
          (mem_zipIdx_reverse_cons_of_mem hz)) _)
      (ht u us.length (mem_zipIdx_reverse_cons u us) v vs.length
        (mem_zipIdx_reverse_cons v vs) _)

/-- **The total along two end-aligned lists with merged ticks.** Suppose that along every
execution:
* each first-list layer run alone charges at most `aloneU`;
* each second-list layer run alone charges at most `aloneV`;
* each merged tick of a first-list and a second-list layer charges at most `tickTotal`.

Then the chain charges at most the extra layers alone plus `min m n` ticks, as in
`alignedErrorRev_pathError_le`. Here `m` and `n` are the lengths of the two lists.
`crates/binary-jolt-verifier/src/chains.rs:64` (`Chains::ticks`) -/
theorem mergedAlignedErrorRev_pathError_le (aloneU aloneV tickTotal : ℝ≥0∞) :
    (us : List (Layer O X)) → (vs : List (SplitLayer O Y)) →
    (∀ u ∈ us, ∀ path, ∑ node ∈ challengeNodesOn oracleRoles u.aloneSpec path,
      u.aloneError node ≤ aloneU) →
    (∀ v ∈ vs, ∀ path, ∑ node ∈ challengeNodesOn oracleRoles v.layer.aloneSpec path,
      v.layer.aloneError node ≤ aloneV) →
    (∀ u ∈ us, ∀ v ∈ vs, ∀ path,
      ∑ node ∈ challengeNodesOn oracleRoles (mergedTickSpec u v.layer v.split) path,
        mergedTickError u v.layer v.split node ≤ tickTotal) →
    ∀ path, ∑ node ∈ challengeNodesOn oracleRoles (mergedAlignedSpecRev us vs) path,
      mergedAlignedErrorRev us vs node ≤
        ((us.length - vs.length : ℕ) : ℝ≥0∞) * aloneU +
          ((vs.length - us.length : ℕ) : ℝ≥0∞) * aloneV +
          (min us.length vs.length : ℕ) * tickTotal := fun us vs hu hv ht path =>
  (mergedAlignedErrorRev_pathError_le_sum (fun _ => aloneU) (fun _ => aloneV)
    (fun _ _ => tickTotal) us vs (fun u _ h => hu u (List.mem_reverse.mp (mem_of_mem_zipIdx h)))
    (fun v _ h => hv v (List.mem_reverse.mp (mem_of_mem_zipIdx h)))
    (fun u _ hu' v _ hv' => ht u (List.mem_reverse.mp (mem_of_mem_zipIdx hu')) v
      (List.mem_reverse.mp (mem_of_mem_zipIdx hv'))) path).trans_eq
    (by simp [alignedPositionBound, Finset.sum_const, nsmul_eq_mul])

/-! ### One merged tick priced as a Keccak tick -/

/-- **The cost of one merged tick whose second layer is priced as a Keccak layer.** It is the
bound of `tick_pathError_le_pairedTickRoundsBound`. The partner layer `u` has opening and closing
costs at most `opening` and `closing`, at most `R` rounds, and degrees at most `D`. The layer `v`
with split opening `w` costs what a Keccak layer with Rust's parameters costs:
* the body nothing, and the point at most `46 / (2 ^ 128 - 2 ^ 64)`;
* its closing at most `2 / 2 ^ 128`, the draw of `β`;
* at most `K` rounds, each of degree at most `3`.

Then the merged tick costs at most `pairedTickRoundsBound K opening closing R D`.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs:342` (`Tick::verify`),
`crates/binary-jolt-verifier/src/chains.rs:134` (`Tick::shared_degrees`) -/
theorem mergedTick_pathError_le_pairedTickRoundsBound (u : Layer O X) (v : Layer O Y)
    (w : SplitOpening O Y v.Claim) {opening closing : ℝ≥0∞} {R D K : ℕ}
    (hopen : ∀ path, ∑ node ∈ challengeNodesOn oracleRoles u.openSpec path,
      u.openError node ≤ opening)
    (hclose : ∀ path, ∑ node ∈ challengeNodesOn oracleRoles u.closeSpec path,
      u.closeError node ≤ closing)
    (hrounds : u.rounds ≤ R) (hdegrees : ∀ j, u.degrees j ≤ D)
    (hwBody : ∀ path, ∑ node ∈ challengeNodesOn oracleRoles w.bodySpec path,
      w.bodyError node ≤ 0)
    (hwPoint : w.pointError ≤ ((46 : ℕ) : ℝ≥0∞) / (productPointCount : ℝ≥0∞))
    (hvClose : ∀ path, ∑ node ∈ challengeNodesOn oracleRoles v.closeSpec path,
      v.closeError node ≤ fieldShare F128 2)
    (hvRounds : v.rounds ≤ K) (hvDegrees : ∀ j, v.degrees j ≤ 3)
    (path : Path (mergedTickSpec u v w)) :
    ∑ node ∈ challengeNodesOn oracleRoles (mergedTickSpec u v w) path, mergedTickError u v w node ≤
      pairedTickRoundsBound K opening closing R D := by
  refine (mergedTick_pathError_le_rounds u v w
    (openV := ((46 : ℕ) : ℝ≥0∞) / (productPointCount : ℝ≥0∞)) (closeV := fieldShare F128 2)
    hopen hwBody ((zero_add _).trans_le hwPoint) hclose hvClose path).trans ?_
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

/-! ### The Keccak stream with merged ticks -/

variable {shape : Shape} (params : Params F128) [SampleableType params.productPoints]
  (hcorrect : params.rmfe.Correct)

/-- Every layer of the reversed Keccak split stream is a split layer `k`. -/
theorem exists_keccakSplitLayer_of_mem {v : SplitLayer (keccakTables shape F128)
    (LayerState shape F128)} (hv : v ∈ (keccakSplitStream params hcorrect).layers.reverse) :
    ∃ k, keccakSplitLayer params k = v := by
  rw [List.mem_reverse, keccakSplitStream_layers] at hv
  exact List.mem_ofFn.mp hv

/-- **The total along an execution of the Keccak stream beside another stream, with merged ticks
and Rust's parameters.** The partner stream `first` has layers whose costs are bounded:
* run alone, at most `alone` along every execution;
* the opening at most `opening`, the closing at most `closing`;
* at most `R` rounds, each of degree at most `D`.

Then along every execution the chain's errors sum to at most `pairedChainBound`. This is the bound
of `keccakPaired_pathError_le`. Each merged tick charges the product point and the two
coefficients on one node.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs:342` (`Tick::verify`),
`crates/binary-jolt-verifier/src/chains.rs:64` (`Chains::ticks`) -/
theorem keccakMergedPaired_pathError_le (hparams : params = ghashParams)
    (first : LayerStream (keccakTables shape F128) X) {alone opening closing : ℝ≥0∞} {R D : ℕ}
    (halone : ∀ u ∈ first.layers, ∀ path,
      ∑ node ∈ challengeNodesOn oracleRoles u.aloneSpec path, u.aloneError node ≤ alone)
    (hopen : ∀ u ∈ first.layers, ∀ path,
      ∑ node ∈ challengeNodesOn oracleRoles u.openSpec path, u.openError node ≤ opening)
    (hclose : ∀ u ∈ first.layers, ∀ path,
      ∑ node ∈ challengeNodesOn oracleRoles u.closeSpec path, u.closeError node ≤ closing)
    (hrounds : ∀ u ∈ first.layers, u.rounds ≤ R)
    (hdegrees : ∀ u ∈ first.layers, ∀ j, u.degrees j ≤ D)
    (path : Path (mergedChainsSpec (some first) (some (keccakSplitStream params hcorrect)))) :
    ∑ node ∈ challengeNodesOn oracleRoles
        (mergedChainsSpec (some first) (some (keccakSplitStream params hcorrect))) path,
      mergedChainsError (some first) (some (keccakSplitStream params hcorrect)) node ≤
        pairedChainBound shape first.layers.length alone opening closing R D := by
  refine (mergedAlignedErrorRev_pathError_le alone (keccakLayerBound shape)
    (pairedTickBound shape opening closing R D) first.layers.reverse
    (keccakSplitStream params hcorrect).layers.reverse
    (fun u hu => halone u (List.mem_reverse.mp hu))
    (fun v hv path => by
      obtain ⟨k, rfl⟩ := exists_keccakSplitLayer_of_mem params hcorrect hv
      exact (layer_pathError_le params shape path).trans (hparams ▸ layerError_ghash_le shape))
    (fun u hu v hv path => by
      obtain ⟨k, rfl⟩ := exists_keccakSplitLayer_of_mem params hcorrect hv
      have hu := List.mem_reverse.mp hu
      exact keccakMergedTick_pathError_le params hparams u (hopen u hu) (hclose u hu)
        (hrounds u hu) (hdegrees u hu) k path) path).trans_eq ?_
  rw [List.length_reverse, List.length_reverse, keccakSplitStream_length, pairedChainBound]

/-- **The total along an execution of the Keccak stream alone, in the chain with merged ticks**,
is at most `depth` times `layerError`. It is the bound of `keccakStream_alone_pathError_le`, since
without a first stream there is no shared tick.
`crates/binary-jolt-keccak-gkr/src/verify.rs:374` (`VerificationClaim::verify_layer`) -/
theorem keccakSplitStream_alone_pathError_le
    (path : Path (mergedChainsSpec (X := Unit) none
      (some (keccakSplitStream params hcorrect (shape := shape))))) :
    ∑ node ∈ challengeNodesOn oracleRoles
        (mergedChainsSpec (X := Unit) none
          (some (keccakSplitStream params hcorrect (shape := shape)))) path,
      mergedChainsError (X := Unit) none (some (keccakSplitStream params hcorrect)) node ≤
        shape.depth * layerError params shape := by
  refine (aloneErrorRev_pathError_le (layerError params shape) _ (fun u hu path => ?_)
    path).trans_eq (by rw [List.length_reverse, keccakSplitStream_toStream_layers,
      keccakStream_length])
  rw [List.mem_reverse, keccakSplitStream_toStream_layers, keccakStream_layers] at hu
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hu
  exact layer_pathError_le params shape path

/-! ### A merged tick with a moved Keccak split layer -/

/-- **The cost of one merged tick with a moved Keccak split layer, with Rust's parameters.** It
is the bound of `widenedTick_pathError_le_rounds`. The split layer `k` moves along `route`. The
partner layer `u` on `J` has opening and closing costs at most `opening` and `closing`, at most
`R` rounds and degrees at most `D`. Moving a split layer keeps its costs, so the bound is that of
`mergedTick_pathError_le_pairedTickRoundsBound`.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs:342` (`Tick::verify`),
`crates/binary-jolt-verifier/src/chains.rs:134` (`Tick::shared_degrees`) -/
theorem widenedMergedTick_pathError_le_rounds (hparams : params = ghashParams) {J : OracleBundle}
    (route : OracleMap J (keccakTables shape F128)) (u : Layer J X) {opening closing : ℝ≥0∞}
    {R D : ℕ}
    (hopen : ∀ path, ∑ node ∈ challengeNodesOn oracleRoles u.openSpec path,
      u.openError node ≤ opening)
    (hclose : ∀ path, ∑ node ∈ challengeNodesOn oracleRoles u.closeSpec path,
      u.closeError node ≤ closing)
    (hrounds : u.rounds ≤ R) (hdegrees : ∀ j, u.degrees j ≤ D) (k : Fin shape.depth)
    (path : Path (mergedTickSpec u ((keccakSplitLayer params k).widen route).layer
      ((keccakSplitLayer params k).widen route).split)) :
    ∑ node ∈ challengeNodesOn oracleRoles (mergedTickSpec u
        ((keccakSplitLayer params k).widen route).layer
        ((keccakSplitLayer params k).widen route).split) path,
      mergedTickError u ((keccakSplitLayer params k).widen route).layer
        ((keccakSplitLayer params k).widen route).split node ≤
        pairedTickRoundsBound shape.layerRounds opening closing R D := by
  subst hparams
  exact mergedTick_pathError_le_pairedTickRoundsBound u _ _ hopen hclose hrounds hdegrees
    (fun path => (layerBody_pathError ghashParams _ path).le) ghash_productError_le
    (fun path => (draw_pathError _ _ path).le) le_rfl (fun _ => le_rfl) path

end BinaryJoltQed.Piop.Keccak
