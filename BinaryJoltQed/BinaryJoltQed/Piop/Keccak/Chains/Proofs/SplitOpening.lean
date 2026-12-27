import BinaryJoltQed.Piop.Chains.Proofs.MergedTickPath
import BinaryJoltQed.Piop.Keccak.ArkLib.Sound.PathError
import BinaryJoltQed.Piop.Keccak.Chains.Proofs.Member
import BinaryJoltQed.Piop.Keccak.Chains.SplitOpening

/-!
# Soundness of the split opening of a Keccak GKR layer

The opening of layer `k`, split at its product point (`layerSplitOpening`), is sound in the
sense of `Chains.SplitOpening.Sound`. Its language between the body and the point is
`honestProductLanguage`: the product coefficients are the honest ones.

* The body reduces a claim at level `k` to the honest product. A false claim with a passing
  check has a dishonest product, since the honest product passes exactly for a true claim.
* From the honest product, every point gives a true Sum-check claim.
* From a dishonest product, a uniform point gives a true Sum-check claim with probability at most
  `(productBits - 1) / |S|`. Two distinct polynomials of fewer than `productBits` coefficients
  agree at fewer than `productBits` points.

Running the body, drawing the point and finishing is the opening `layerOpening` of `chainLayer`.

## Main statements

* `layerBody_secure`: the body is complete and sound, with no error.
* `layerFinish_le`: the bound on the point.
* `layerSplitOpening_sound`: the split opening is sound.
* `layerSplitOpening_eval`: the split opening's verifier agrees with that of `layerOpening`.
* `layerBody_pathError`, `keccakMergedTick_pathError_eq_tick`: the merged tick with a Keccak
  layer charges what `tick` charges along matching paths.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak

open scoped ENNReal
open Interactive Interaction OracleComp Choreo MvPolynomial
open BinaryJoltQed.Piop.Hosted BinaryJoltQed.Piop.Chains BinaryJoltQed.Verifier.Transcript

variable {shape : Shape} (params : Params F128) (k : Fin shape.depth)
  (hcorrect : params.rmfe.Correct)

include hcorrect in
/-- **The honest product passes exactly for a true claim.** The honest product coefficients of a
claim pass the product check exactly when the claim holds at level `k`. -/
theorem checkProduct_stepProduct_iff (claim : Claim shape F128) (tables : KeccakTables) :
    checkProduct params.rmfe k claim (stepProduct params k claim tables) ↔
      claim.Holds (levelStates shape tables.start k) := by
  rw [stepProduct, packedProduct_check (projectProduct_embedding hcorrect),
    levelStates_succ shape tables.start k.isLt]

include hcorrect in
/-- **The body is secure.** From a claim at level `k`, the honest product passes the check. From
a false claim, a product that passes the check is not the honest one. The body draws nothing,
so its error is zero. -/
theorem layerBody_secure (extra : KeccakTables → Prop) :
    Secure True (layerBody params k) (restrict (streamLanguage shape k) extra)
      (restrict (honestProductLanguage params k) extra)
      (restrict (honestProductLanguage params k) extra) (fun _ => 0) where
  complete _ := by
    rintro ⟨state, d⟩ w ⟨hx, hExtra⟩ obs hobs
    have hcheck := (checkProduct_stepProduct_iff params k hcorrect state.claim d).mpr hx
    have hdec : decide (checkProduct params.rmfe k state.claim
        (stepProduct params k state.claim d)) = true := decide_eq_true hcheck
    simp only [jointRun, layerBody, withInputOracles, jointRunAux_send, liftUnif_pure, pure_bind,
      jointRunAux_finish, simulateQ_pure, support_pure, Set.mem_singleton_iff, OracleMap.weaken,
      PrefixOf.map, OracleMap.comp, OracleMap.id, Function.comp_apply, hdec] at hobs
    subst hobs
    exact ⟨rfl, rfl, hExtra⟩
  sound := RBRSoundnessTree.oracleVerifier_rbrSoundnessUsing _ _ _ _ _ fun ⟨state, d⟩ hx =>
    .messageKeep fun product => .done fun _ acc => by
      obtain ⟨hhonest, hExtra⟩ := accepted_mem acc
      have hcheck : checkProduct params.rmfe k state.claim product :=
        of_decide_eq_true (accepted_checks acc _ (List.mem_singleton_self _))
      change product = stepProduct params k state.claim d at hhonest
      rw [hhonest] at hcheck
      exact hx ⟨(checkProduct_stepProduct_iff params k hcorrect state.claim d).mp hcheck, hExtra⟩

variable [SampleableType params.productPoints]

include hcorrect in
/-- **The claim at a point is true exactly when the product agrees with the honest one there.**
The Sum-check claim of `layerFinish` at `s` is true exactly when the product polynomial at `s`
equals the honest product polynomial at `s`. -/
theorem layerFinish_mem_iff (m : LayerState shape F128 × (Fin params.rmfe.productBits → F128))
    (d : KeccakTables) (s : params.productPoints) :
    (layerFinish params m s, d) ∈ (chainLayer params k).claimLanguage ↔
      polyEval m.2 s = polyEval (stepProduct params k m.1.claim d) s := by
  have honest := packedProduct_eval hcorrect (polyEval_embedding params.rmfe) m.1.claim
    (levelStates shape d.start (k.val + 1)) s
  change polyEval m.2 s = cubeSum (layerSummand (stepFrame params k m.1.claim d s)) ↔ _
  rw [← packHolds_zero_iff _ 0]
  unfold LayerFrame.PackHolds at honest ⊢
  exact ⟨fun h => h.trans honest.symm, fun h => h.trans honest⟩

include hcorrect in
/-- **The bound on the point.** From a dishonest product, a uniform product point gives a true
Sum-check claim with probability at most `(productBits - 1) / |S|`. -/
theorem layerFinish_le (m : LayerState shape F128 × (Fin params.rmfe.productBits → F128))
    (d : KeccakTables) (hm : (m, d) ∉ honestProductLanguage params k) :
    Pr{let s ← $ᵗ params.productPoints}[(layerFinish params m s, d) ∈
        (chainLayer params k).claimLanguage] ≤
      ((params.rmfe.productBits - 1 : ℕ) : ℝ≥0∞) / (params.productPoints.card : ℝ≥0∞) := by
  classical
  let event : F128 → Prop := fun s => polyEval m.2 s = polyEval (stepProduct params k m.1.claim d) s
  have hevent : ∀ s : params.productPoints,
      (layerFinish params m s, d) ∈ (chainLayer params k).claimLanguage ↔ event s :=
    layerFinish_mem_iff params k hcorrect m d
  simp only [hevent]
  rw [prob_subtype params.productPoints event]
  exact coefficient_collision _ event _ _ fun _ h => ⟨hm, h⟩

include hcorrect in
/-- **The split opening of layer `k` is sound.** Its body reduces a claim at level `k` to the
honest product (`honestProductLanguage`). Its point reaches true Sum-check claims of
`chainLayer` with the error `(productBits - 1) / |S|`.

The premise `hcorrect` says the packing is correct. The honest product then passes the check
for a true claim, and its polynomial is the true sum at every point. -/
theorem layerSplitOpening_sound :
    (layerSplitOpening params k).Sound (streamLanguage shape k) (honestProductLanguage params k)
      (chainLayer params k).claimLanguage where
  body extra := layerBody_secure params k hcorrect extra
  finish_mem m d hm s := (layerFinish_mem_iff params k hcorrect m d s).mpr
    (by rw [show m.2 = _ from hm])
  point_le m d hm := layerFinish_le params k hcorrect m d hm

omit [SampleableType params.productPoints] in
/-- **The split opening runs as the opening of `chainLayer`.** On every input, oracle data and
transcript, the body, then the draw of the product point, then `layerFinish`, gives the same
checks, output and output data as `layerOpening`. The honest messages are the same too: both send
`stepProduct`. So the merged tick runs the same messages, checks and draws as the tick with this
layer's opening.

Read `s.eval d tr` as the checks, the output statement and the output data of the verifier of `s`
on the data `d` and the transcript `tr`. -/
theorem layerSplitOpening_eval (state : LayerState shape F128) (d : (keccakTables shape F128).Data)
    (tr : OracleTranscript (openLayerProtocolSpec params)) :
    ((layerBody params k state).bind fun m =>
        drawThen (O := keccakTables shape F128) (layerFinish params) m).eval d tr =
      (layerOpening params k state).eval d tr := by
  obtain ⟨product, s, ⟨⟩⟩ := tr
  rfl

/-! ### The error along a path -/

omit [SampleableType params.productPoints] in
/-- **The body charges nothing.** The body draws nothing, so every error sums to zero along every
path. -/
theorem layerBody_pathError (e : ChallengeNode oracleRoles (layerBodySpec params) → ℝ≥0∞)
    (path : PFunctor.FreeM.Path (layerBodySpec params)) :
    ∑ node ∈ challengeNodesOn oracleRoles (layerBodySpec params) path, e node = 0 := by
  obtain ⟨_, ⟨⟩⟩ := path
  rw [sum_challengeNodesOn_sender (h := rfl), challengeNodesOn_pure, Finset.sum_empty]

/-- **The merged tick with a Keccak layer charges what `tick` charges.** Take a path `p` of the
merged tick and a path `q` of `tick` with the same first opening and the same batched rounds,
reports and closings. The two sums of errors are equal. The Keccak opening charges
`(productBits - 1) / |S|` on every path. The body charges nothing, and the point charges that
same share. -/
theorem keccakMergedTick_pathError_eq_tick {X : Type} (u : Layer (keccakTables shape F128) X)
    (p : PFunctor.FreeM.Path
      (mergedTickSpec u (chainLayer params k) (layerSplitOpening params k)))
    (q : PFunctor.FreeM.Path (tickSpec u (chainLayer params k)))
    (first : tickFirstPath u (chainLayer params k) q =
      mergedTickFirstPath u (chainLayer params k) (layerSplitOpening params k) p)
    (tail : tickTailPath u (chainLayer params k) q =
      mergedTickTailPath u (chainLayer params k) (layerSplitOpening params k) p) :
    ∑ node ∈ challengeNodesOn oracleRoles
        (mergedTickSpec u (chainLayer params k) (layerSplitOpening params k)) p,
        mergedTickError u (chainLayer params k) (layerSplitOpening params k) node =
      ∑ node ∈ challengeNodesOn oracleRoles (tickSpec u (chainLayer params k)) q,
        tickError u (chainLayer params k) node :=
  mergedTick_pathError_eq_tick _ _ _ p q first tail (by
    have body : ∑ node ∈ challengeNodesOn oracleRoles (layerSplitOpening params k).bodySpec
        (mergedTickBodyPath u (chainLayer params k) (layerSplitOpening params k) p),
        (layerSplitOpening params k).bodyError node = 0 := layerBody_pathError params _ _
    rw [body, zero_add]
    exact messageDraw_pathError _ _ _ _)

end BinaryJoltQed.Piop.Keccak
