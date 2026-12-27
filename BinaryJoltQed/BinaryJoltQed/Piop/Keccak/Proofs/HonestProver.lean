import BinaryJoltQed.Piop.Keccak.Proofs.Chain

/-!
# The honest prover of the Keccak GKR as a term

The honest prover of the whole reduction has three parts.
* The head: the prover commits `middleValue`, the true middle sum.
* The chain: before layer `k`, the prover runs the verifier on its own earlier messages. This
  gives the claim before layer `k` (`honestChainClaim`). It then answers with
  `honestLayerProver` for that claim and the states before layer `k`.
* The tail: `honestTailProver` from the chain's last claim. Its rounds run `productProver`,
  which needs no interpolation because each tail summand is a sum of products of two affine
  factors.

All three parts are explicit terms. The tail passes under the hypotheses of
`honestTailProver_complete`: the field has characteristic two and the last claim holds on the
segment starts. With more than one segment, the word tail must also be defined and the committed
scalar must equal `middleValue`. `honestReductionProver_complete` supplies all of them.

## Main definitions

* `honestChainClaim`, `honestChainProver`: the claims and the provers of the chain.
* `honestCommitted`, `honestReductionProver`: the whole prover.

## Main statements

* `honestChainProver_complete`: the chain accepts, and its last claim is true.
* `honestReductionProver_complete`: the whole reduction accepts with true openings.

`crates/binary-jolt-keccak-gkr/src/backend.rs:243` (`GkrSchedule::prove_head`)
-/

namespace BinaryJoltQed.Piop.Keccak

variable {F : Type} [Field F] [DecidableEq F] (params : Params F) {shape : Shape}

/-! ### The chain -/

/-- **The claim before layer `k` on the honest path.** Before layer `0` it is `first`. Each
later claim is what the verifier outputs after layer `k`, on the messages of
`honestLayerProver`. If the verifier rejected, the claim stays the same. That never happens
when `first` is true (`honestChainProver_complete`). Only the challenges of the layers before
`k` matter (`honestChainClaim_congr`). -/
noncomputable def honestChainClaim (first : Claim shape F) (start : States)
    (challenges : Fin shape.depth → LayerChallenges shape F) : ℕ → Claim shape F
  | 0 => first
  | k + 1 =>
    if hk : k < shape.depth then
      (verifyLayer params ⟨k, hk⟩ (honestChainClaim first start challenges k)
        ((honestLayerProver params (honestChainClaim first start challenges k)
          (levelStates shape start (k + 1))).messages (challenges ⟨k, hk⟩))
        (challenges ⟨k, hk⟩)).getD (honestChainClaim first start challenges k)
    else honestChainClaim first start challenges k

/-- The claim before layer `k` reads only the challenges of the layers before `k`. -/
theorem honestChainClaim_congr (first : Claim shape F) (start : States)
    {r t : Fin shape.depth → LayerChallenges shape F} :
    (k : ℕ) → (∀ i : Fin shape.depth, i.val < k → r i = t i) →
    honestChainClaim params first start r k = honestChainClaim params first start t k
  | 0, _ => rfl
  | k + 1, h => by
    have ih := honestChainClaim_congr first start k fun i hi => h i (Nat.lt_succ_of_lt hi)
    simp only [honestChainClaim]
    split_ifs with hk
    · rw [ih, h ⟨k, hk⟩ (Nat.lt_succ_self k)]
    · exact ih

/-- **The honest prover of the chain.** At layer `k` it sends the messages of
`honestLayerProver` for the claim before layer `k` and the states before layer `k`.
`crates/binary-jolt-keccak-gkr/src/backend.rs:404` (`ProvingClaim::prove_layer`) -/
noncomputable def honestChainProver (first : Claim shape F) (start : States) :
    ChainProver shape F params.rmfe.productBits :=
  fun k challenges => honestLayerProver params (honestChainClaim params first start challenges k)
    (levelStates shape start (k.val + 1))

/-- **The honest chain accepts, and its last claim is true.** The first claim must hold on the
segment ends. Then for every choice of challenges the verifier accepts the chain. Its output is
`honestChainClaim` after the last layer, which holds on the segment starts. The field has
characteristic two and the packing is correct.
`crates/binary-jolt-keccak-gkr/src/backend.rs:404` (`ProvingClaim::prove_layer`) -/
theorem honestChainProver_complete [CharP F 2] (hcorrect : params.rmfe.Correct)
    (first : Claim shape F) (start : States) (hholds : first.Holds (levelStates shape start 0))
    (challenges : Fin shape.depth → LayerChallenges shape F) :
    verifyChain params first ((honestChainProver params first start).messages challenges)
        challenges = some (honestChainClaim params first start challenges shape.depth) ∧
      (honestChainClaim params first start challenges shape.depth).Holds
        (levelStates shape start shape.depth) := by
  have key (k : ℕ) (hk : k ≤ shape.depth) :
      chainPrefix params first (honestChainProver params first start) challenges k =
          some (honestChainClaim params first start challenges k) ∧
        (honestChainClaim params first start challenges k).Holds (levelStates shape start k) := by
    induction k with
    | zero => exact ⟨rfl, hholds⟩
    | succ k ih =>
      obtain ⟨hprefix, htrue⟩ := ih (Nat.le_of_succ_le hk)
      have hk' : k < shape.depth := hk
      have hmsg : (honestChainProver params first start).messages challenges ⟨k, hk'⟩ =
          (honestLayerProver params (honestChainClaim params first start challenges k)
            (levelStates shape start (k + 1))).messages (challenges ⟨k, hk'⟩) := by
        simp only [ChainProver.messages, honestChainProver]
        rw [honestChainClaim_congr params first start (r := layersBefore challenges k)
          (t := challenges) k fun i hi => by simp [layersBefore, hi]]
      obtain ⟨next, hnext, hholds'⟩ := honestLayerProver_complete params hcorrect ⟨k, hk'⟩
        (honestChainClaim params first start challenges k) (levelStates shape start (k + 1))
        (by rw [levelStates_succ shape start hk']; exact htrue) (challenges ⟨k, hk'⟩)
      have hclaim : honestChainClaim params first start challenges (k + 1) = next := by
        simp [honestChainClaim, hk', hnext]
      rw [chainPrefix_succ _ _ _ _ k hk', hprefix, Option.bind_some, hmsg, hnext, hclaim]
      exact ⟨rfl, hholds'⟩
  have h := key shape.depth le_rfl
  rwa [chainPrefix_depth] at h

/-! ### The whole reduction -/

/-- **The honest committed scalar**: `middleValue`, the true middle sum at the head point. -/
def honestCommitted (output : OutputClaim shape F) (start : States)
    (head : HeadChallenges shape F) : Fin shape.middleCount → F :=
  fun _ => middleValue params output start head

/-- **The honest prover of the whole reduction.** It commits `honestCommitted`. The chain runs
`honestChainProver` from the first claim. The tail runs `honestTailProver` from the chain's last
claim. `start` is the table of segment starts.
`crates/binary-jolt-keccak-gkr/src/backend.rs:243` (`GkrSchedule::prove_head`) -/
noncomputable def honestReductionProver (output : OutputClaim shape F) (start : States) :
    ReductionProver shape F params.rmfe.productBits where
  committed := honestCommitted params output start
  chain head := honestChainProver params
    (firstClaim params output (committedScalar shape (honestCommitted params output start head))
      head) start
  tail head layers := honestTailProver params output head
    (honestChainClaim params
      (firstClaim params output (committedScalar shape (honestCommitted params output start head))
        head) start layers shape.depth) start

/-- **The honest prover makes the whole reduction accept with true openings.** The output claim
must hold on the tables `start` and `outputs`. The field has characteristic two, the packing is
correct and the word tail is defined.
`crates/binary-jolt-keccak-gkr/src/backend.rs:243` (`GkrSchedule::prove_head`) -/
theorem honestReductionProver_complete [CharP F 2] (hcorrect : params.rmfe.Correct)
    (htail : params.WordTailDefined) (output : OutputClaim shape F) (start : States)
    (outputs : ℕ → BitState) (hholds : output.Holds params start outputs)
    (challenges : ReductionChallenges shape F) :
    ∃ claims, verifyReduction params output
        ((honestReductionProver params output start).messages challenges) challenges =
          some claims ∧
      claims.Holds start outputs := by
  obtain ⟨head, r, t⟩ := challenges
  have hmiddle : committedScalar shape (honestCommitted params output start head) =
      middleValue params output start head :=
    committedScalar_eq_middleValue _ _ _ _ _ (fun h => by simp [committedScalar, honestCommitted, h])
  have hfirst : (firstClaim params output
      (committedScalar shape (honestCommitted params output start head)) head).Holds
        (levelStates shape start 0) := by
    rw [hmiddle, firstClaim_middleValue_iff]
    refine Finset.sum_congr rfl fun m _ => congrArg (_ * ·) (Finset.sum_congr rfl fun lane _ => ?_)
    unfold expectedLanes
    split
    · rw [hholds.1.1 m.val ‹_› lane]
    · rw [show m.val = shape.segments - 1 by omega, hholds.1.2 lane]
  obtain ⟨hchain, hlast⟩ := honestChainProver_complete params hcorrect _ start hfirst r
  obtain ⟨claims, hv, hb⟩ := honestTailProver_complete params (fun _ => htail) output head _ _
    start hlast (fun _ => hmiddle) t
  refine ⟨claims, ?_, hb, ?_⟩
  · simpa only [verifyReduction, ReductionProver.messages, honestReductionProver,
      hchain] using hv
  · rw [verifyTail_output _ _ _ _ _ _ _ hv]
    exact output_opening_complete params htail output outputs hholds.2 head.2

end BinaryJoltQed.Piop.Keccak
