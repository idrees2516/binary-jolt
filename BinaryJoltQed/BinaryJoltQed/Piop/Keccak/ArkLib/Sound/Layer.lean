import BinaryJoltQed.Piop.Keccak.ArkLib.Sound.Steps
import BinaryJoltQed.Piop.Keccak.Proofs.Rounds
import BinaryJoltQed.Piop.Keccak.Proofs.Terminal

/-!
# Round-by-round soundness of one layer of the Keccak GKR

Layer `k` turns a claim about the states at level `k` into a claim about level `k + 1`. Its state
after each move is the relation that `LayerRoundByRound` bounds, at the states of level `k + 1`:

* after `s`: the first pack relation at the product polynomial;
* after each pack and segment round: the pack relation;
* after each position round: the position relation;
* after `β`: the next claim about level `k + 1`.

`chain_rbr` gives the errors, and this file only places them at the nodes of `keccakLayerWith`.
Each language also carries a condition `side` on the tables. The layer never changes it, so a
false `side` makes every state false.

## Main results

* `openLayer_sound`, `closeLayer_sound`: the opening and the close of a layer.
* `keccakLayerWith_sound`: one layer, for every honest prover, with the errors
  `layerRoundError`.
* `keccakLayer_sound`: the same for the honest prover of the whole reduction.
-/

namespace BinaryJoltQed.Piop.Keccak

open Interactive Interaction OracleComp PFunctor FreeM Choreo
open scoped ENNReal

section Diagonal

variable {O : OracleBundle} {A T : Type} {p : OracleProtocolSpec} [HasUniformChallenges p]

/-- **A script chosen by its input.** On input `a` the script `s a` runs on `a`. It is sound
when each `s a` is sound from the data that make `a` an input of `relIn`. -/
theorem sound_diag {s : A → A → Choreo .oracle (.base O) O Unit Unit T p}
    {relIn : Set (A × O.Data)} {relOut : Set (T × O.Data)} {e : ChallengeNode oracleRoles p → ℝ≥0∞}
    (h : ∀ a, (oracleVerifier (s a)).rbrSoundnessUsing {x | (a, x.2) ∈ relIn} relOut
      ⟨uniformDraw p⟩ e) :
    (oracleVerifier fun a => s a a).rbrSoundnessUsing relIn relOut ⟨uniformDraw p⟩ e :=
  Hosted.specializeSound (s := s) (mid := fun a => {x | (a, x.2) ∈ relIn}) id (fun _ _ h => h) h

end Diagonal

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] (params : Params F)
  {shape : Shape}

/-- **The language before layer `k`.** The claim of the state holds on the states at level `k`,
and the side condition holds on the tables. -/
def layerLanguage (side : KeccakTables → Prop) (k : ℕ) :
    Set (LayerState shape F × (keccakTables shape F).Data) :=
  {x | x.1.claim.Holds (levelStates shape x.2.start k) ∧ side x.2}

/-- The frame of the relations inside layer `k` for the claim `claim`, the tables `d` and the
product point `s`. The relations read the states at level `k + 1`. -/
def layerFrame (k : ℕ) (claim : Claim shape F) (d : KeccakTables) (s : F) : LayerFrame shape F :=
  ⟨params.rmfe, levelStates shape d.start (k + 1), s, claim.point, claim.weights⟩

variable (hcorrect : params.rmfe.Correct) (side : KeccakTables → Prop) (k : Fin shape.depth)

include hcorrect in
/-- From a false claim, a passing product message makes the first pack relation true for at
most a `(productBits - 1) / |S|` share of product points `s`. -/
theorem open_bound (claim : Claim shape F) (d : KeccakTables)
    (hx : ¬ (claim.Holds (levelStates shape d.start k) ∧ side d))
    (product : Fin params.rmfe.productBits → F) :
    uniformProb params.productPoints (fun s => checkProduct params.rmfe k claim product ∧
        (layerFrame params k claim d s).PackHolds 0 0 (polyEval product s) ∧ side d) ≤
      ((params.rmfe.productBits - 1 : ℕ) : ℝ≥0∞) / (params.productPoints.card : ℝ≥0∞) := by
  have rbr := chain_rbr params hcorrect shape d.start k
  by_cases hs : side d
  · have hfalse : ¬ claim.Holds (layerStates shape k (levelStates shape d.start (k.val + 1))) := by
      rw [rbr.2]
      exact fun h => hx ⟨h, hs⟩
    exact (uniformProb_mono fun _ h => ⟨h.1, h.2.1⟩).trans (rbr.1.product claim hfalse product)
  · exact uniformProb_le_of_forall_not (fun _ h => hs h.2.2) _

include hcorrect in
/-- From a false pack relation, one pack or segment round makes the next one true for at most a
`3 / |F|` share of challenges. -/
theorem pack_bound (claim : Claim shape F) (s : F) (i : Fin shape.yVars) (r : Fin shape.yVars → F)
    (v : F) (d : KeccakTables) (hx : ¬ ((layerFrame params k claim d s).PackHolds i r v ∧ side d))
    (c : Fin 2 → F) :
    uniformProb Finset.univ (fun x => (layerFrame params k claim d s).PackHolds (i.val + 1)
      (Function.update r i x) (eqRound (claim.point i) c x v) ∧ side d) ≤ fieldShare F 3 := by
  by_cases hs : side d
  · refine (uniformProb_mono fun _ h => h.1).trans ?_
    rw [fieldShare_eq, Nat.cast_ofNat]
    exact (chain_rbr params hcorrect shape d.start k).1.packRound s claim.point claim.weights i r v
      (fun h => hx ⟨h, hs⟩) c
  · exact uniformProb_le_of_forall_not (fun _ h => hs h.2) _

include hcorrect in
/-- From a false position relation, one position round makes the next one true for at most a
`3 / |F|` share of challenges. -/
theorem position_bound (claim : Claim shape F) (s : F) (pack : Fin shape.yVars → F)
    (i : Fin localVars) (r : Fin localVars → F) (v : F) (d : KeccakTables)
    (hx : ¬ ((layerFrame params k claim d s).PositionHolds pack i r v ∧ side d)) (c : Fin 3 → F) :
    uniformProb Finset.univ (fun x => (layerFrame params k claim d s).PositionHolds pack
      (i.val + 1) (Function.update r i x) (cubicRound c x v) ∧ side d) ≤ fieldShare F 3 := by
  by_cases hs : side d
  · refine (uniformProb_mono fun _ h => h.1).trans ?_
    rw [fieldShare_eq, Nat.cast_ofNat]
    exact (chain_rbr params hcorrect shape d.start k).1.positionRound s claim.point claim.weights
      pack i r v (fun h => hx ⟨h, hs⟩) c
  · exact uniformProb_le_of_forall_not (fun _ h => hs h.2) _

include hcorrect in
/-- From a false last position relation, a passing terminal check makes the next claim true for
at most a `2 / |F|` share of `β`. -/
theorem close_bound (state : LayerState shape F) (s : F) (pack : Fin shape.yVars → F)
    (localPoint : Fin localVars → F) (value : F) (d : KeccakTables)
    (hx : ¬ ((layerFrame params k state.claim d s).PositionHolds pack localVars localPoint value ∧
      side d))
    (terminals : Fin 3 → F) :
    uniformProb Finset.univ (fun beta => layerTerm state.claim.weights
        (∑ i, instanceWeights params.rmfe s i) terminals localPoint = value ∧
      (nextClaim (shape := shape) (instanceWeights params.rmfe s) pack localPoint beta
        terminals).Holds (levelStates shape d.start (k.val + 1)) ∧ side d) ≤ fieldShare F 2 := by
  by_cases hs : side d
  · by_cases hc : layerTerm state.claim.weights (∑ i, instanceWeights params.rmfe s i) terminals
        localPoint = value
    · refine (uniformProb_mono fun _ h => h.2.1).trans ?_
      rw [fieldShare_eq, Nat.cast_ofNat]
      exact (chain_rbr params hcorrect shape d.start k).1.beta s state.claim.point
        state.claim.weights pack localPoint value terminals (fun h => hx ⟨h, hs⟩) hc
    · exact uniformProb_le_of_forall_not (fun _ h => hc h.1) _
  · exact uniformProb_le_of_forall_not (fun _ h => hs h.2.2) _

variable [SampleableType F] [SampleableType params.productPoints]

omit [SampleableType F] in
include hcorrect in
/-- **The opening of layer `k`.** If the claim is false at level `k`, the first pack relation
at the product polynomial holds for at most a `(productBits - 1) / |S|` share of `s`. -/
theorem openLayer_sound {S : Type} (claim : Claim shape F)
    (honest : (keccakTables shape F).Data → Fin params.rmfe.productBits → F) :
    (oracleVerifier (openLayer (S := S) params k claim honest)).rbrSoundnessUsing
      {x | claim.Holds (levelStates shape x.2.start k) ∧ side x.2}
      {x | (layerFrame params k claim x.2 x.1.2).PackHolds 0 0 (polyEval x.1.1 x.1.2) ∧ side x.2}
      ⟨uniformDraw (openLayerProtocolSpec params)⟩
      (fun _ => ((params.rmfe.productBits - 1 : ℕ) : ℝ≥0∞) / (params.productPoints.card : ℝ≥0∞)) :=
  RBRSoundnessTree.oracleVerifier_rbrSoundnessUsing _ _ _ _ _ fun ⟨_, d⟩ hx =>
    .messageKeep fun product => .oracleChallenge
      (fun s => checkProduct params.rmfe k claim product ∧
        (layerFrame params k claim d s).PackHolds 0 0 (polyEval product s) ∧ side d)
      (fun _ => (prob_subtype params.productPoints (fun s => checkProduct params.rmfe k claim
          product ∧ (layerFrame params k claim d s).PackHolds 0 0 (polyEval product s) ∧
            side d)).trans_le (open_bound params hcorrect side k claim d hx product))
      fun _ => .done fun bad acc =>
        bad ⟨of_decide_eq_true (accepted_checks acc _ (List.mem_singleton_self _)), accepted_mem acc⟩

omit [SampleableType params.productPoints] in
include hcorrect in
/-- **The close of layer `k`.** If the last position relation is false, a passing terminal
check makes the next claim hold at level `k + 1` for at most a `2 / |F|` share of `β`. -/
theorem closeLayer_sound {S : Type} (state : LayerState shape F) (s : F)
    (pack : Fin shape.yVars → F) (localPoint : Fin localVars → F) (value : F)
    (honest : (keccakTables shape F).Data → Fin 3 → F) :
    (oracleVerifier (closeLayer (S := S) params state k s pack localPoint value honest))
      |>.rbrSoundnessUsing
      {x | (layerFrame params k state.claim x.2 s).PositionHolds pack localVars localPoint value ∧
        side x.2}
      (layerLanguage side (k.val + 1)) ⟨uniformDraw (closeLayerProtocolSpec F)⟩
      (fun _ => fieldShare F 2) :=
  RBRSoundnessTree.oracleVerifier_rbrSoundnessUsing _ _ _ _ _ fun ⟨_, d⟩ hx =>
    .messageKeep fun terminals => .oracleChallenge
      (fun beta => layerTerm state.claim.weights (∑ i, instanceWeights params.rmfe s i) terminals
          localPoint = value ∧
        (nextClaim (shape := shape) (instanceWeights params.rmfe s) pack localPoint beta
          terminals).Holds (levelStates shape d.start (k.val + 1)) ∧ side d)
      (fun _ => (prob_uniform _).trans_le
        (close_bound params hcorrect side k state s pack localPoint value d hx terminals))
      fun _ => .done fun bad acc =>
        bad ⟨of_decide_eq_true (accepted_checks acc _ (List.mem_singleton_self _)), accepted_mem acc⟩

include hcorrect in
/-- **Round-by-round soundness of layer `k`, for every honest prover.** From a claim that is
false at level `k`, the layer reaches a true claim at level `k + 1` with the errors
`layerRoundError` at its nodes. The side condition on the tables is carried through unchanged.
The honest prover `honest` plays no part: soundness is a property of the verifier.

`chain_rbr` gives the bound at each challenge. The rest places these bounds along the
composition of `keccakLayerWith`.
`crates/binary-jolt-keccak-gkr/src/verify.rs:383`, `advance_layer` -/
theorem keccakLayerWith_sound
    (honest : LayerState shape F → KeccakTables → LayerProver shape F params.rmfe.productBits) :
    (oracleVerifier (keccakLayerWith params k honest)).rbrSoundnessUsing
      (layerLanguage side k) (layerLanguage side (k.val + 1))
      ⟨uniformDraw (layerProtocolSpec params shape)⟩ (layerRoundError params shape) := by
  refine sound_bind
    (relMid := fun state : LayerState shape F =>
      {x : ((Fin params.rmfe.productBits → F) × params.productPoints) × (keccakTables shape F).Data |
        (layerFrame params k state.claim x.2 x.1.2).PackHolds 0 0 (polyEval x.1.1 x.1.2) ∧
          side x.2})
    (fun state => ?_) (fun state => ?_)
  · exact sound_const (s := openLayer (S := LayerState shape F) params k state.claim _) state
      (fun _ _ h => h) (openLayer_sound params hcorrect side k state.claim _)
  refine sound_bind
    (relMid := fun opened : (Fin params.rmfe.productBits → F) × params.productPoints =>
      {x : ((Fin shape.yVars → F) × F) × (keccakTables shape F).Data |
        (layerFrame params k state.claim x.2 opened.2).PackHolds shape.yVars x.1.1 x.1.2 ∧
          side x.2})
    (fun opened => ?_) (fun opened => ?_)
  · exact sound_const _ (fun _ _ h => h) (sumcheckRounds_sound (B := keccakTables shape F) _ _
      (fun i r v d => (layerFrame params k state.claim d opened.2).PackHolds i r v ∧ side d)
      (fieldShare F 3) fun i r v d hx c =>
        pack_bound params hcorrect side k state.claim opened.2 i r v d hx c)
  refine sound_bind
    (relMid := fun pack : (Fin shape.yVars → F) × F =>
      {x : ((Fin localVars → F) × F) × (keccakTables shape F).Data |
        (layerFrame params k state.claim x.2 opened.2).PositionHolds pack.1 localVars x.1.1
          x.1.2 ∧ side x.2})
    (fun pack => ?_) (fun pack => ?_)
  · refine sound_const _ (fun _ d h => ?_) (sumcheckRounds_sound (B := keccakTables shape F) _ _
        (fun i r v d => (layerFrame params k state.claim d opened.2).PositionHolds pack.1 i r v ∧
          side d)
        (fieldShare F 3) fun i r v d hx c =>
          position_bound params hcorrect side k state.claim opened.2 pack.1 i r v d hx c)
    exact ⟨(pack_end _ _ _).mpr h.1, h.2⟩
  exact sound_diag fun positions =>
    closeLayer_sound params hcorrect side k state opened.2 pack.1 positions.1 positions.2 _

include hcorrect in
/-- **Round-by-round soundness of layer `k`.** From a claim that is false at level `k`, the
layer reaches a true claim at level `k + 1` with the errors `layerRoundError` at its nodes. The
side condition on the tables is carried through unchanged. It is `keccakLayerWith_sound` for the
honest prover of the whole reduction.
`crates/binary-jolt-keccak-gkr/src/verify.rs:383`, `advance_layer` -/
theorem keccakLayer_sound (output : OutputClaim shape F) (head : HeadChallenges shape F) :
    (oracleVerifier (keccakLayer params output head k)).rbrSoundnessUsing
      (layerLanguage side k) (layerLanguage side (k.val + 1))
      ⟨uniformDraw (layerProtocolSpec params shape)⟩ (layerRoundError params shape) :=
  keccakLayerWith_sound params hcorrect side k _

end BinaryJoltQed.Piop.Keccak
