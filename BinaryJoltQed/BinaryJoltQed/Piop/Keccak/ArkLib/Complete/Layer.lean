import BinaryJoltQed.Piop.Keccak.ArkLib.Complete.Steps
import BinaryJoltQed.Piop.Keccak.Proofs.Chain

/-!
# Completeness of one Keccak GKR layer

Before each layer a relation `LayerGoal` states the following. For all remaining challenges,
the rest of `verifyReduction` accepts the honest messages, and its openings hold. One layer of
`keccakGkr` keeps this relation from layer `k` to layer `k + 1`.

## Main results

* `honestProver_spec`: the honest prover accepts on every challenge.
* `layerGoal_step`: the relation before layer `k` gives the one before layer `k + 1`.
* `keccakLayer_complete`: one layer keeps the relation.
-/

namespace BinaryJoltQed.Piop.Keccak

open Interactive Interaction OracleComp Choreo

variable {F : Type} [Field F]

/-! ### The verifier after a prefix of layers -/

section Accept

variable [DecidableEq F] (params : Params F) {shape : Shape} (output : OutputClaim shape F)
  (head : HeadChallenges shape F) (committed : F)

/-- The honest prover accepts on every challenge when the output claim holds on the tables. It is
`honestReductionProver_complete` for the segment starts of the tables. -/
theorem honestProver_spec [CharP F 2] (hcorrect : params.rmfe.Correct)
    (htail : params.WordTailDefined) (d : KeccakTables)
    (h : output.Holds params d.start d.outputs) (challenges : ReductionChallenges shape F) :
    ∃ claims, verifyReduction params output
        ((honestProver params output d).messages challenges) challenges = some claims ∧
      claims.Holds d.start d.outputs :=
  honestReductionProver_complete params hcorrect htail output d.start d.outputs h challenges

/-- The layers from index `k` on, run by the verifier from `claim` on the honest messages. -/
noncomputable def chainFrom (d : KeccakTables) (k : ℕ) (claim : Claim shape F)
    (layers : Fin shape.depth → LayerChallenges shape F) : Option (Claim shape F) :=
  ((List.finRange shape.depth).drop k).foldlM
    (fun current i => verifyLayer params i current
      (((honestProver params output d).chain head).messages layers i) (layers i)) claim

/-- The verifier from layer `k` on: the remaining layers, then the tail with the committed
scalar `committed`. -/
noncomputable def restFrom (d : KeccakTables) (k : ℕ) (claim : Claim shape F)
    (layers : Fin shape.depth → LayerChallenges shape F) (tail : TailChallenges shape F) :
    Option (Claims shape F) :=
  (chainFrom params output head d k claim layers).bind fun last =>
    verifyTail params output head committed last
      (((honestProver params output d).tail head layers).messages tail) tail

/-- From layer `k`, the verifier first runs layer `k`. -/
theorem chainFrom_succ (d : KeccakTables) (k : Fin shape.depth) (claim : Claim shape F)
    (layers : Fin shape.depth → LayerChallenges shape F) :
    chainFrom params output head d k.val claim layers =
      (verifyLayer params k claim (((honestProver params output d).chain head).messages layers k)
        (layers k)).bind fun next => chainFrom params output head d (k.val + 1) next layers := by
  unfold chainFrom
  rw [List.drop_eq_getElem_cons (by simp), List.foldlM_cons, List.getElem_finRange]
  rfl

/-- After the last layer only the tail remains. -/
theorem restFrom_depth (d : KeccakTables) (claim : Claim shape F)
    (layers : Fin shape.depth → LayerChallenges shape F) (tail : TailChallenges shape F) :
    restFrom params output head committed d shape.depth claim layers tail =
      verifyTail params output head committed claim
        (((honestProver params output d).tail head layers).messages tail) tail := by
  unfold restFrom chainFrom
  rw [List.drop_of_length_le (by simp)]
  rfl

/-- From layer zero and the first claim, the verifier is `verifyReduction`. -/
theorem restFrom_zero (d : KeccakTables) (layers : Fin shape.depth → LayerChallenges shape F)
    (tail : TailChallenges shape F) :
    verifyReduction params output ((honestProver params output d).messages (head, layers, tail))
        (head, layers, tail) =
      restFrom params output head
        (committedScalar shape ((honestProver params output d).committed head)) d 0
        (firstClaim params output
          (committedScalar shape ((honestProver params output d).committed head)) head)
        layers tail := by
  unfold verifyReduction restFrom chainFrom verifyChain
  dsimp only [ReductionProver.messages]
  rw [List.drop_zero]
  split <;> rename_i h <;> rw [h] <;> rfl

/-- **The goal before layer `k`.** The challenges of layer `k` and later are still zero. For all
remaining challenges, the rest of the verifier accepts the honest messages with true openings. -/
def LayerGoal (k : ℕ) (state : LayerState shape F) (d : KeccakTables) : Prop :=
  (∀ i : Fin shape.depth, k ≤ i.val → state.layers i = 0) ∧
    ∀ layers tail, (∀ i : Fin shape.depth, i.val < k → layers i = state.layers i) →
      ∃ claims, restFrom params output head committed d k state.claim layers tail = some claims ∧
        claims.Holds d.start d.outputs

/-- What an accepting layer verifier checks. The product check passes. The terminal check against
the value after the rounds passes. The output is `nextClaim` at the challenges.
`crates/binary-jolt-keccak-gkr/src/verify.rs:383`, `advance_layer` -/
theorem verifyLayer_some {k : Fin shape.depth} {claim : Claim shape F}
    {messages : LayerMessages shape F params.rmfe.productBits} {s beta : F}
    {pack : Fin shape.yVars → F} {localPoint : Fin localVars → F} {next : Claim shape F}
    (h : verifyLayer params k claim messages (s, pack, localPoint, beta) = some next) :
    checkProduct params.rmfe k claim messages.product ∧
      layerTerm claim.weights (∑ i, instanceWeights params.rmfe s i) messages.terminals
          localPoint =
        foldRounds (fun j value => cubicRound (messages.positionRounds j) (localPoint j) value)
          (foldRounds
            (fun j value => eqRound (claim.point j) (messages.packRounds j) (pack j) value)
            (polyEval messages.product s)) ∧
      next = nextClaim (instanceWeights params.rmfe s) pack localPoint beta messages.terminals := by
  unfold verifyLayer at h
  dsimp only at h
  split_ifs at h with h₁ h₂
  exact ⟨h₁, h₂, (Option.some.inj h).symm⟩

omit [DecidableEq F] in
/-- Challenges that agree below `k` have the same prefix before `k`. -/
theorem layersBefore_eq {layers other : Fin shape.depth → LayerChallenges shape F} {k : ℕ}
    (h : ∀ i : Fin shape.depth, i.val < k → layers i = other i) :
    layersBefore layers k = layersBefore other k := by
  funext i
  unfold layersBefore
  split_ifs with hi
  · exact h i hi
  · rfl

/-- **One layer keeps the goal.** Before layer `k`, every layer challenge makes the layer
verifier accept the honest messages. Then the goal holds before layer `k + 1`. -/
theorem layerGoal_step {k : Fin shape.depth} {state : LayerState shape F} {d : KeccakTables}
    (h : LayerGoal params output head committed k state d) (lc : LayerChallenges shape F) :
    ∃ next, verifyLayer params k state.claim
        ((layerProver params output head d state.layers k).messages lc) lc = some next ∧
      LayerGoal params output head committed (k.val + 1)
        ⟨Function.update state.layers k lc, next⟩ d := by
  have hsplit (layers : Fin shape.depth → LayerChallenges shape F)
      (hl : ∀ i : Fin shape.depth, i.val < k.val → layers i = state.layers i) (hk : layers k = lc)
      (tail : TailChallenges shape F) :
      restFrom params output head committed d k.val state.claim layers tail =
        (verifyLayer params k state.claim
          ((layerProver params output head d state.layers k).messages lc) lc).bind fun next =>
            restFrom params output head committed d (k.val + 1) next layers tail := by
    rw [restFrom, chainFrom_succ, Option.bind_assoc, ← hk]
    simp only [ChainProver.messages, layerProver, layersBefore_eq hl]
    rfl
  have hbelow (i : Fin shape.depth) (hi : i.val < k.val) :
      Function.update state.layers k lc i = state.layers i :=
    Function.update_of_ne (fun e => by rw [e] at hi; omega) _ _
  obtain ⟨claims, hc, -⟩ := h.2 (Function.update state.layers k lc) 0 hbelow
  rw [hsplit _ hbelow (Function.update_self _ _ _)] at hc
  obtain ⟨next, hnext, -⟩ := Option.bind_eq_some_iff.mp hc
  refine ⟨next, hnext, fun i hi => ?_, fun layers tail hl => ?_⟩
  · dsimp only
    rw [Function.update_of_ne (fun e => by rw [e] at hi; omega)]
    exact h.1 i (by omega)
  · dsimp only at hl
    have hl' (i : Fin shape.depth) (hi : i.val < k.val) : layers i = state.layers i := by
      rw [hl i (by omega), hbelow i hi]
    have hk : layers k = lc := by rw [hl k (by omega), Function.update_self]
    obtain ⟨claims, hc, hholds⟩ := h.2 layers tail hl'
    rw [hsplit layers hl' hk, hnext] at hc
    exact ⟨claims, hc, hholds⟩

end Accept

/-! ### One layer -/

section LayerSteps

variable [DecidableEq F] (params : Params F) {shape : Shape} (output : OutputClaim shape F)
  (head : HeadChallenges shape F) (committed : F) (k : Fin shape.depth)
  (state : LayerState shape F)

/-- The goal after the position rounds of layer `k`, at the local point and its final value. The
terminal check passes. Every `β` leads to the goal before layer `k + 1`. -/
def PositionGood (s : F) (pack : Fin shape.yVars → F) (d : KeccakTables)
    (localPoint : Fin localVars → F) (value : F) : Prop :=
  layerTerm state.claim.weights (∑ i, instanceWeights params.rmfe s i)
      ((layerProver params output head d state.layers k).terminals s pack localPoint) localPoint =
    value ∧
  ∀ beta, LayerGoal params output head committed (k.val + 1)
    ⟨Function.update state.layers k (s, pack, localPoint, beta),
      nextClaim (instanceWeights params.rmfe s) pack localPoint beta
        ((layerProver params output head d state.layers k).terminals s pack localPoint)⟩ d

/-- The goal after the pack and segment rounds of layer `k`. Every local point leads to
`PositionGood` by the honest position rounds. -/
def PackGood (s : F) (d : KeccakTables) (pack : Fin shape.yVars → F) (value : F) : Prop :=
  ∀ localPoint : Fin localVars → F, PositionGood params output head committed k state s pack d
    localPoint (foldRounds (fun j current => cubicRound
      ((layerProver params output head d state.layers k).positionRound s pack j
        (prefixOf localPoint j.val)) (localPoint j) current) value)

/-- The goal after the opening of layer `k`, at the product message and the product point `s`.
Every pack point leads to `PackGood` by the honest pack rounds. -/
def OpenGood (d : KeccakTables) (product : Fin params.rmfe.productBits → F) (s : F) : Prop :=
  ∀ pack : Fin shape.yVars → F, PackGood params output head committed k state s d pack
    (foldRounds (fun j current => eqRound (state.claim.point j)
      ((layerProver params output head d state.layers k).packRound s j (prefixOf pack j.val))
        (pack j) current) (polyEval product s))

/-- Before layer `k`, the honest product passes the product check and leads to `OpenGood` at
every product point. -/
theorem layerGoal_open {d : KeccakTables} (h : LayerGoal params output head committed k state d) :
    checkProduct params.rmfe k state.claim
        (layerProver params output head d state.layers k).product ∧
      ∀ s, OpenGood params output head committed k state d
        (layerProver params output head d state.layers k).product s := by
  refine ⟨?_, fun s pack localPoint => ⟨?_, fun beta => ?_⟩⟩
  · obtain ⟨next, hnext, -⟩ := layerGoal_step params output head committed h (0, 0, 0, 0)
    exact (verifyLayer_some params hnext).1
  · obtain ⟨next, hnext, -⟩ :=
      layerGoal_step params output head committed h (s, pack, localPoint, 0)
    exact (verifyLayer_some params hnext).2.1
  · obtain ⟨next, hnext, hgoal⟩ :=
      layerGoal_step params output head committed h (s, pack, localPoint, beta)
    rw [(verifyLayer_some params hnext).2.2] at hgoal
    exact hgoal

/-- **The opening of a layer is complete.** The honest product passes the check, and the output
satisfies `Good` at every product point. -/
theorem openLayer_complete {S : Type} (claim : Claim shape F)
    (product : (keccakTables shape F).Data → Fin params.rmfe.productBits → F)
    (Good : (keccakTables shape F).Data → (Fin params.rmfe.productBits → F) →
      params.productPoints → Prop)
    {relIn : Set ((S × (keccakTables shape F).Data) × Unit)}
    (h : ∀ x ∈ relIn, checkProduct params.rmfe k claim (product x.1.2) ∧
      ∀ s, Good x.1.2 (product x.1.2) s) :
    PerfectlyComplete (openLayer params k claim product) relIn
      {x | Good x.1.2 x.1.1.1 x.1.1.2} := by
  rintro ⟨stmt, d⟩ w hin obs hobs
  have hfacts := h _ hin
  dsimp only at hfacts
  obtain ⟨hcheck, hgood⟩ := hfacts
  have hdec : decide (checkProduct params.rmfe k claim (product d)) = true := decide_eq_true hcheck
  simp only [jointRun, openLayer, withInputOracles, jointRunAux_send, liftUnif_pure, pure_bind,
    jointRunAux_check, jointRunAux_challenge, jointRunAux_finish, simulateQ_bind, simulateQ_pure,
    support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop,
    VerifierComp.eval_monadPure, OracleMap.weaken, PrefixOf.map, OracleMap.comp, OracleMap.id,
    Function.comp_apply, List.all_nil, Bool.and_true, ite_true, support_simulateQ_liftChalMessage,
    support_drawRootChal, Set.mem_univ, true_and, hdec] at hobs
  obtain ⟨_, ⟨s, rfl⟩, rfl⟩ := hobs
  exact ⟨rfl, hgood s⟩

/-- **The close of a layer is complete.** The honest terminal values pass the terminal check,
and the output satisfies `Good` at every `β`. -/
theorem closeLayer_complete {S : Type} (s : F) (pack : Fin shape.yVars → F)
    (localPoint : Fin localVars → F) (value : F)
    (terminals : (keccakTables shape F).Data → Fin 3 → F)
    (Good : (keccakTables shape F).Data → LayerState shape F → Prop)
    {relIn : Set ((S × (keccakTables shape F).Data) × Unit)}
    (h : ∀ x ∈ relIn, layerTerm state.claim.weights (∑ i, instanceWeights params.rmfe s i)
        (terminals x.1.2) localPoint = value ∧
      ∀ beta, Good x.1.2 ⟨Function.update state.layers k (s, pack, localPoint, beta),
        nextClaim (instanceWeights params.rmfe s) pack localPoint beta (terminals x.1.2)⟩) :
    PerfectlyComplete (closeLayer params state k s pack localPoint value terminals) relIn
      {x | Good x.1.2 x.1.1} := by
  rintro ⟨stmt, d⟩ w hin obs hobs
  have hfacts := h _ hin
  dsimp only at hfacts
  obtain ⟨hcheck, hgood⟩ := hfacts
  simp only [jointRun, closeLayer, withInputOracles, jointRunAux_send, liftUnif_pure, pure_bind,
    jointRunAux_check, jointRunAux_challenge, jointRunAux_finish, simulateQ_bind, simulateQ_pure,
    support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop,
    VerifierComp.eval_monadPure, OracleMap.weaken, PrefixOf.map, OracleMap.comp, OracleMap.id,
    Function.comp_apply, List.all_nil, Bool.and_true, ite_true, support_simulateQ_liftChalMessage,
    support_drawRootChal, Set.mem_univ, true_and, hcheck, decide_true] at hobs
  obtain ⟨_, ⟨beta, rfl⟩, rfl⟩ := hobs
  exact ⟨rfl, hgood beta⟩

/-- **Layer `k` is complete.** It keeps the goal from before layer `k` to before layer `k + 1`. -/
theorem keccakLayer_complete :
    PerfectlyComplete (keccakLayer params output head k)
      {x | LayerGoal params output head committed k x.1.1 x.1.2}
      {x | LayerGoal params output head committed (k.val + 1) x.1.1 x.1.2} := by
  refine complete_bind
    (relMid := fun state : LayerState shape F =>
      {x | OpenGood params output head committed k state x.1.2 x.1.1.1 x.1.1.2})
    (fun state => ?_) (fun state => ?_)
  · refine complete_fix state (fun _ hx => hx.1) (openLayer_complete params k state.claim _
      (fun d product s => OpenGood params output head committed k state d product s) ?_)
    rintro ⟨⟨a, d⟩, w⟩ ⟨ha, hgoal⟩
    obtain rfl : a = state := ha
    have hopen := layerGoal_open params output head committed k a hgoal
    exact ⟨hopen.1, fun s => hopen.2 s⟩
  refine complete_bind
    (relMid := fun opened : (Fin params.rmfe.productBits → F) × params.productPoints =>
      {x : (((Fin shape.yVars → F) × F) × (keccakTables shape F).Data) × Unit |
        PackGood params output head committed k state opened.2 x.1.2 x.1.1.1 x.1.1.2})
    (fun opened => ?_) (fun opened => ?_)
  · refine complete_const _ ?_ (sumcheckRounds_complete (B := keccakTables shape F) _ _
      (PackGood params output head committed k state opened.2))
    rintro a d ⟨ha, hgood⟩
    obtain rfl : a = opened := ha
    exact hgood
  refine complete_bind
    (relMid := fun pack : (Fin shape.yVars → F) × F =>
      {x : (((Fin localVars → F) × F) × (keccakTables shape F).Data) × Unit |
        PositionGood params output head committed k state opened.2 pack.1 x.1.2 x.1.1.1 x.1.1.2})
    (fun pack => ?_) (fun pack => ?_)
  · refine complete_const _ ?_ (sumcheckRounds_complete (B := keccakTables shape F) _ _
      (PositionGood params output head committed k state opened.2 pack.1))
    rintro a d ⟨ha, hgood⟩
    obtain rfl : a = pack := ha
    exact hgood
  refine complete_diag fun positions => complete_fix positions (fun _ hx => hx.1)
    (closeLayer_complete params k state _ _ _ _ _
      (fun d next => LayerGoal params output head committed (k.val + 1) next d) ?_)
  rintro ⟨⟨a, d⟩, w⟩ ⟨ha, hgood⟩
  obtain rfl : a = positions := ha
  exact hgood

end LayerSteps

end BinaryJoltQed.Piop.Keccak
