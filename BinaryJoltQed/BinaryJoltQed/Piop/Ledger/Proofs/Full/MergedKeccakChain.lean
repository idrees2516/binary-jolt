import BinaryJoltQed.Piop.Ledger.Proofs.Full.KeccakChain
import BinaryJoltQed.Piop.Ledger.Defs.Full.KeccakSplitStream
import BinaryJoltQed.Piop.Keccak.Chains.Proofs.MergedPairedErrorBound

/-!
# The error of the Keccak chain with merged ticks, as the ledger's sum

Rust's shared tick draws the Keccak product point and the two batching coefficients together.
The chain with merged ticks (`Chains.mergedChains`) charges that draw on one node. This file
bounds that chain's error along every execution by the ledger's error of its tick schedule. The
statements are those of `Piop/Ledger/Proofs/Full/KeccakChain.lean`, for the Keccak stream with
split openings. The bound is the same, since a merged tick costs at most what a tick costs.

## Main statements

* `keccakMergedPaired_pathError_le_tickSchedule`: the chain's error against the ledger's ticks.
* `keccakMergedChain_pathError_le_tickSchedule_of_costs`: the same, for any BitZ stream with the
  costs of `BitzChainCosts`.
* `keccakMergedChain_pathError_le_tickSchedule`: the full configuration's chain, with the BitZ
  stream `Integer.taggedBitzStream` and the Keccak stream `fullKeccakSplitStream`.

The tick is `Tick::verify` at `crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::Tick::verify`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Ledger.Full

open scoped ENNReal NNReal
open Interactive Interaction PFunctor FreeM Choreo
open BinaryJoltQed.Verifier.Transcript
open BinaryJoltQed.Piop.Chains (Layer LayerStream SplitLayer mergedChainsSpec mergedChainsError)
open BinaryJoltQed.Piop.Keccak (Params keccakTables keccakSplitLayer widenedKeccakSplitStream
  widenedKeccakSplitStream_layers widenedKeccakSplitStream_length
  widenedMergedTick_pathError_le_rounds layer_pathError_le layerError_ghash_le keccakLayerBound
  mergedAlignedErrorRev_pathError_le_sum mem_of_mem_zipIdx pairedTickRoundsBound)
open BinaryJoltQed.Piop.Keccak.Concrete (ghashParams packing_correct)
open BinaryJoltQed.Piop.Keccak.Link (gkrShape)

/-- **The Keccak chain with merged ticks, against the ledger's tick schedule.** The premises are
those of `keccakPaired_pathError_le_tickSchedule`. The Keccak stream is the split stream
`widenedKeccakSplitStream`, on the bundle `J` of the BitZ stream `first`.

Then along every execution the chain's errors sum to at most `eventsError (tickSchedule ..)`.
`crates/binary-jolt-verifier/src/chains.rs::Chains::ticks`,
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::Tick::verify` -/
theorem keccakMergedPaired_pathError_le_tickSchedule {bits : ℕ}
    (schedule : Integer.ExponentSchedule bits) (keccak : KeccakShape)
    {shape : BinaryJoltQed.Piop.Keccak.Shape} (params : Params F128)
    [SampleableType params.productPoints] (hcorrect : params.rmfe.Correct)
    (hparams : params = ghashParams) (hrounds : shape.layerRounds = keccak.layerRounds)
    (hdepth : shape.depth = keccakDepth) {J : OracleBundle}
    (route : OracleMap J (keccakTables shape F128)) {X : Type} (first : LayerStream J X)
    (hcount : first.layers.length = schedule.layerCount)
    {alone opening closing : ℕ → ℝ≥0∞} {D : ℕ} (hD : D ≤ 5)
    (halone : ∀ u i, (u, i) ∈ first.layers.zipIdx → ∀ path,
      ∑ node ∈ challengeNodesOn oracleRoles u.aloneSpec path, u.aloneError node ≤ alone i)
    (hopen : ∀ u i, (u, i) ∈ first.layers.zipIdx → ∀ path,
      ∑ node ∈ challengeNodesOn oracleRoles u.openSpec path, u.openError node ≤ opening i)
    (hclose : ∀ u i, (u, i) ∈ first.layers.zipIdx → ∀ path,
      ∑ node ∈ challengeNodesOn oracleRoles u.closeSpec path, u.closeError node ≤ closing i)
    (hbitzRounds : ∀ u i, (u, i) ∈ first.layers.zipIdx → u.rounds ≤ schedule.parentVars i)
    (hdegrees : ∀ u ∈ first.layers, ∀ j, u.degrees j ≤ D)
    (hloneLedger : ∀ bitz, alone bitz ≤ eventsError (loneLayerEvents schedule bitz))
    (hpartner : ∀ bitz, opening bitz + closing bitz ≤ eventsError (tickPartnerEvents bitz))
    (path : Path (mergedChainsSpec (some first)
      (some (widenedKeccakSplitStream params hcorrect route)))) :
    ∑ node ∈ challengeNodesOn oracleRoles
        (mergedChainsSpec (some first) (some (widenedKeccakSplitStream params hcorrect route)))
        path,
      mergedChainsError (some first) (some (widenedKeccakSplitStream params hcorrect route))
        node ≤
        eventsError (tickSchedule schedule keccak) := by
  have hkeccak : ∀ {v : SplitLayer J _} {j}, (v, j) ∈
      (widenedKeccakSplitStream params hcorrect route).layers.reverse.reverse.zipIdx →
      ∃ k, (keccakSplitLayer params k).widen route = v := by
    intro v j hv
    have hv' := mem_of_mem_zipIdx hv
    rw [List.reverse_reverse, widenedKeccakSplitStream_layers] at hv'
    exact List.mem_ofFn.mp hv'
  refine (mergedAlignedErrorRev_pathError_le_sum
    (fun i => chainTickBound schedule keccak shape alone opening closing D (some i) none)
    (fun j => chainTickBound schedule keccak shape alone opening closing D none (some j))
    (fun i j => chainTickBound schedule keccak shape alone opening closing D (some i) (some j))
    first.layers.reverse (widenedKeccakSplitStream params hcorrect route).layers.reverse
    (fun u i h => halone u i (by rwa [List.reverse_reverse] at h))
    (fun v j h path => by
      obtain ⟨k, rfl⟩ := hkeccak h
      show _ ≤ keccakLayerBound shape
      exact (layer_pathError_le params shape path).trans (hparams ▸ layerError_ghash_le shape))
    (fun u i hu v j hv path => by
      rw [List.reverse_reverse] at hu
      obtain ⟨k, rfl⟩ := hkeccak hv
      calc _ ≤ _ := widenedMergedTick_pathError_le_rounds params hparams route u (hopen u i hu)
            (hclose u i hu) (hbitzRounds u i hu) (hdegrees u (mem_of_mem_zipIdx hu)) k path
        _ = pairedTickRoundsBound keccak.layerRounds (opening i) (closing i)
            (schedule.parentVars i) D := by rw [hrounds]) path).trans ?_
  rw [List.length_reverse, List.length_reverse, hcount, widenedKeccakSplitStream_length, hdepth,
    alignedPositionBound_eq_sum_alignedLayer schedule.layerCount keccakDepth
      (chainTickBound schedule keccak shape alone opening closing D)]
  exact tickSchedule_error_le schedule keccak shape hrounds alone opening closing hD hloneLedger
    hpartner

/-- **The Keccak chain with merged ticks against the ledger, for any BitZ stream with the needed
costs.** The premises are those of `keccakChain_pathError_le_tickSchedule_of_costs`. The Keccak
stream is the split stream `widenedKeccakSplitStream` at shape `gkrShape keccak`.
`crates/binary-jolt-verifier/src/chains.rs::Chains::ticks`,
`crates/binary-jolt-verifier/src/stages/link/keccak.rs::Routing::work_shape` -/
theorem keccakMergedChain_pathError_le_tickSchedule_of_costs {bits : ℕ}
    (schedule : Integer.ExponentSchedule bits) (keccak : KeccakShape)
    (params : Params F128) [SampleableType params.productPoints] (hcorrect : params.rmfe.Correct)
    (hparams : params = ghashParams) {J : OracleBundle}
    (route : OracleMap J (keccakTables (gkrShape keccak) F128)) {X : Type}
    (first : LayerStream J X)
    (hbitz : BitzChainCosts schedule first)
    (path : Path (mergedChainsSpec (some first)
      (some (widenedKeccakSplitStream params hcorrect route)))) :
    ∑ node ∈ challengeNodesOn oracleRoles
        (mergedChainsSpec (some first) (some (widenedKeccakSplitStream params hcorrect route)))
        path,
      mergedChainsError (some first) (some (widenedKeccakSplitStream params hcorrect route))
        node ≤
        eventsError (tickSchedule schedule keccak) :=
  keccakMergedPaired_pathError_le_tickSchedule schedule keccak params hcorrect hparams
    (gkrShape_layerRounds keccak) (gkrShape_depth keccak) route first hbitz.count le_rfl hbitz.alone
    (opening := fun _ => 0) (closing := fun _ => bitzSelectorBound)
    (fun u _ hu => hbitz.opening u (mem_of_mem_zipIdx hu))
    (fun u _ hu => hbitz.closing u (mem_of_mem_zipIdx hu)) hbitz.rounds hbitz.degrees
    (fun bitz => (eventsError_loneLayer schedule bitz).ge)
    (fun bitz => le_of_eq (by simp [eventsError_tickPartner]))
    path

/-- **The full configuration's chain with merged ticks has error at most the ledger's tick
schedule.** The chain runs the BitZ stream `Integer.taggedBitzStream s a p` beside
`fullKeccakSplitStream s a keccak`, both on the joint oracles. The inputs are those of
`keccakChain_pathError_le_tickSchedule`.
`crates/binary-jolt-verifier/src/chains.rs::Chains::ticks`,
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::Tick::verify` -/
theorem keccakMergedChain_pathError_le_tickSchedule (s : Integer.LeafSources)
    (a : Integer.ExponentSchedule s.system.logBits) {q : ℕ} (p : Fin s.system.logBits → ZMod q)
    (keccak : KeccakShape)
    (path : Path (mergedChainsSpec
      (some (Integer.taggedBitzStream s a p (Integer.exponentRoute s a (gkrShape keccak))))
      (some (fullKeccakSplitStream s a keccak)))) :
    ∑ node ∈ challengeNodesOn oracleRoles (mergedChainsSpec
        (some (Integer.taggedBitzStream s a p (Integer.exponentRoute s a (gkrShape keccak))))
        (some (fullKeccakSplitStream s a keccak))) path,
      mergedChainsError
        (some (Integer.taggedBitzStream s a p (Integer.exponentRoute s a (gkrShape keccak))))
        (some (fullKeccakSplitStream s a keccak)) node ≤
        eventsError (tickSchedule a keccak) :=
  keccakMergedChain_pathError_le_tickSchedule_of_costs a keccak ghashParams packing_correct rfl
    (Integer.keccakRoute s a (gkrShape keccak)) _
    (bitzChainCosts_bitzStream a _ _ fun l hl => Integer.taggedLayer_sound s a p _ l hl) path

end BinaryJoltQed.Piop.Ledger.Full
