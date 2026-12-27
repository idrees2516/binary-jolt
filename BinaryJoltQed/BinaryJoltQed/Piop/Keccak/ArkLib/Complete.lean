import BinaryJoltQed.Piop.Keccak.ArkLib.Complete.Layer

/-!
# Completeness of the Keccak GKR oracle reduction

The honest prover of `keccakGkr` sends the messages of `honestReductionProver`, which
`honestReductionProver_complete` shows to be accepted. Its run makes the same checks as `verifyReduction` on the same messages. So every check
passes and the openings hold.

The proof follows the protocol step by step. Before each step a relation states the following.
For all remaining challenges, the rest of `verifyReduction` accepts the honest messages. Its
openings hold. Each step consumes one message or challenge and keeps this relation.

`Complete.Steps` proves this for single steps, and `Complete.Layer` for one layer. This file
treats the tail and composes the whole reduction.

## Main results

* `keccakTail_complete`: the tail turns the relation into true openings.
* `keccakGkr_complete`: perfect completeness of `keccakGkr`, the statement `KeccakGkrComplete`.
-/

namespace BinaryJoltQed.Piop.Keccak

open Interactive Interaction OracleComp Choreo

variable {F : Type} [Field F]

/-! ### The tail -/

section TailSteps

variable [DecidableEq F] (params : Params F) {shape : Shape} (output : OutputClaim shape F)
  (head : HeadChallenges shape F) (committed : F) (state : LayerState shape F)

/-- The openings that the close of the tail outputs. They come from the middle opening `middle`,
the tail points and the bit slices `slices`. -/
def tailClaims (claim : Claim shape F)
    (middle : Option (Opening F (shape.nLog + shape.slotLog + 6)))
    (low : Fin 4 → F) (slot : Fin shape.slotLog → F) (rho : Fin 6 → F) (slices : Fin 64 → F) :
    Claims shape F where
  middle := middle
  inputs :=
    { point := Fin.append (Fin.append (joinInstance low (packPoint claim.point)) slot) rho
      value := ∑ z : Fin 64, eqAt rho z.val * slices z }
  output :=
    wordClaim params.wordBasis (Fin.append output.point head.2)
      (∑ lane : Fin 25, eqAt head.2 lane.val * output.lanes lane)

/-- **The goal before the tail.** For all tail challenges, the tail verifier accepts the honest
messages on the last claim with true openings. -/
def TailGoal (d : KeccakTables) : Prop :=
  ∀ tail, ∃ claims, verifyTail params output head committed state.claim
      ((tailProver params output head d state.layers).messages tail) tail = some claims ∧
    claims.Holds d.start d.outputs

/-- The goal after the input slot rounds, at the slot point and its final value. The input check
passes. Every `ρ` gives true openings. -/
def InputGood (middle : Option (Opening F (shape.nLog + shape.slotLog + 6)))
    (mid : Fin shape.middleRoundCount → F) (low : Fin 4 → F) (d : KeccakTables)
    (slot : Fin shape.slotLog → F) (value : F) : Prop :=
  muAt state.claim.mu low * slotSegment (segmentPoint state.claim.point) slot 0 shape.segments *
      atSlices state.claim.weights (slotLane slot)
        ((tailProver params output head d state.layers).slices mid low slot) = value ∧
    ∀ rho, (tailClaims params output head state.claim middle low slot rho
      ((tailProver params output head d state.layers).slices mid low slot)).Holds
        d.start d.outputs

/-- The goal after the low instance rounds: every slot point leads, by the honest slot rounds,
to `InputGood`. -/
def LowGood (middle : Option (Opening F (shape.nLog + shape.slotLog + 6)))
    (mid : Fin shape.middleRoundCount → F) (d : KeccakTables) (low : Fin 4 → F) (value : F) :
    Prop :=
  ∀ slot : Fin shape.slotLog → F, InputGood params output head state middle mid low d slot
    (foldRounds (fun j current => quadRound
      ((tailProver params output head d state.layers).slotRound mid low j (prefixOf slot j.val))
        (slot j) current) value)

/-- The goal after the middle word `words`. Every low point leads to `LowGood` by the honest low
rounds from the last claim. -/
def WordGood (mid : Fin shape.middleRoundCount → F) (d : KeccakTables)
    (words : Fin shape.middleCount → F) : Prop :=
  ∀ low : Fin 4 → F, LowGood params output head state (middleOpening params output mid words) mid d
    low (foldRounds (fun j current => quadRound
      ((tailProver params output head d state.layers).lowRound mid j (prefixOf low j.val))
        (low j) current) state.claim.value)

/-- The goal after the middle slot rounds: the honest middle word passes the middle check, and
`WordGood` holds for it. -/
def MiddleGood (d : KeccakTables) (mid : Fin shape.middleRoundCount → F) (value : F) : Prop :=
  middleExpected head mid ((tailProver params output head d state.layers).middleWord mid) =
      value ∧
    WordGood params output head state mid d
      ((tailProver params output head d state.layers).middleWord mid)

omit [Field F] [DecidableEq F] in
/-- Without a middle point the rounds leave the value unchanged. -/
theorem foldRounds_middle_empty (h : ¬ 1 < shape.segments)
    (step : Fin shape.middleRoundCount → F → F) (value : F) : foldRounds step value = value := by
  have hn : (List.finRange shape.middleRoundCount).length = 0 := by
    simp [Shape.middleRoundCount, h]
  unfold foldRounds
  rw [List.eq_nil_of_length_eq_zero hn]
  rfl

/-- What an accepting tail verifier checks. The middle check passes in the form of
`middleExpected`. The input check against the value after the rounds passes. The output is
`tailClaims`. The committed scalar must be
zero for one segment, where `middleExpected` is zero.
`crates/binary-jolt-keccak-gkr/src/verify.rs:441`, `verify_tail_inner` -/
theorem verifyTail_some (hcommitted : ¬ 1 < shape.segments → committed = 0)
    {claim : Claim shape F} {messages : TailMessages shape F}
    {mid : Fin shape.middleRoundCount → F} {low : Fin 4 → F} {slot : Fin shape.slotLog → F}
    {rho : Fin 6 → F} {claims : Claims shape F}
    (h : verifyTail params output head committed claim messages (mid, low, slot, rho) =
      some claims) :
    middleExpected head mid messages.middleWord =
        foldRounds (fun j value => quadRound (messages.middleRounds j) (mid j) value)
          committed ∧
      muAt claim.mu low * slotSegment (segmentPoint claim.point) slot 0 shape.segments *
          atSlices claim.weights (slotLane slot) messages.slices =
        foldRounds (fun j value => quadRound (messages.slotRounds j) (slot j) value)
          (foldRounds (fun j value => quadRound (messages.lowRounds j) (low j) value)
            claim.value) ∧
      claims = tailClaims params output head claim (middleOpening params output mid
        messages.middleWord) low slot rho messages.slices := by
  dsimp only [verifyTail] at h
  split at h
  · contradiction
  rename_i middle hmiddle
  split_ifs at h with hinput
  cases h
  unfold verifyMiddle at hmiddle
  dsimp only at hmiddle
  split_ifs at hmiddle with hs hcheck
  · cases hmiddle
    have hslot : middleSlotPoint mid = fun i : Fin shape.slotLog =>
        mid ⟨i.val, by simp [Shape.middleRoundCount, hs]⟩ := by
      funext i
      simp [middleSlotPoint, hs]
    refine ⟨?_, hinput, ?_⟩
    · rw [middleExpected, ite_eq_left hs, hslot, committedScalar, dite_eq_left hs]
      exact hcheck
    · rw [tailClaims, middleOpening, ite_eq_left hs, hslot, committedScalar, dite_eq_left hs]
  · cases hmiddle
    refine ⟨?_, hinput, ?_⟩
    · rw [foldRounds_middle_empty hs, hcommitted hs]
      simp [middleExpected, hs]
    · simp [tailClaims, middleOpening, hs]

/-- Before the tail, every middle point leads, by the honest middle rounds from the committed
scalar, to `MiddleGood`. -/
theorem tailGoal_middle (hcommitted : ¬ 1 < shape.segments → committed = 0) {d : KeccakTables}
    (h : TailGoal params output head committed state d) (mid : Fin shape.middleRoundCount → F) :
    MiddleGood params output head state d mid (foldRounds (fun j current => quadRound
      ((tailProver params output head d state.layers).middleRound j (prefixOf mid j.val))
        (mid j) current) committed) := by
  refine ⟨?_, fun low slot => ⟨?_, fun rho => ?_⟩⟩
  · obtain ⟨claims, hc, -⟩ := h (mid, 0, 0, 0)
    exact (verifyTail_some params output head committed hcommitted hc).1
  · obtain ⟨claims, hc, -⟩ := h (mid, low, slot, 0)
    exact (verifyTail_some params output head committed hcommitted hc).2.1
  · obtain ⟨claims, hc, hholds⟩ := h (mid, low, slot, rho)
    rw [(verifyTail_some params output head committed hcommitted hc).2.2] at hholds
    exact hholds

/-- **The middle word is complete.** The honest word passes the middle check, and the output
satisfies `Good`. -/
theorem sendMiddleWord_complete {S : Type} (mid : Fin shape.middleRoundCount → F) (value : F)
    (honest : (keccakTables shape F).Data → Fin shape.middleCount → F)
    (Good : (keccakTables shape F).Data → (Fin shape.middleCount → F) → Prop)
    {relIn : Set ((S × (keccakTables shape F).Data) × Unit)}
    (h : ∀ x ∈ relIn,
      middleExpected head mid (honest x.1.2) = value ∧ Good x.1.2 (honest x.1.2)) :
    PerfectlyComplete (sendMiddleWord head mid value honest) relIn {x | Good x.1.2 x.1.1} := by
  refine PerfectlyComplete.bind (sendValues_complete _ honest
    (fun words d => middleExpected head mid words = value ∧ Good d words) h) ?_
  rintro ⟨words, d⟩ w ⟨hcheck, hgood⟩ obs hobs
  dsimp only at hcheck hgood
  simp only [jointRun, withInputOracles, jointRunAux_finish, hcheck, decide_true] at hobs
  obtain rfl := OracleComp.eq_of_mem_support_pure _ hobs
  exact ⟨rfl, hgood⟩

/-- **The close of the tail is complete.** The honest slices pass the input check, and every `ρ`
gives true openings. -/
theorem closeTail_complete {S : Type} (claim : Claim shape F)
    (middle : Option (Opening F (shape.nLog + shape.slotLog + 6))) (low : Fin 4 → F)
    (slot : Fin shape.slotLog → F) (value : F) (slices : (keccakTables shape F).Data → Fin 64 → F)
    {relIn : Set ((S × (keccakTables shape F).Data) × Unit)}
    (h : ∀ x ∈ relIn, muAt claim.mu low * slotSegment (segmentPoint claim.point) slot 0
        shape.segments * atSlices claim.weights (slotLane slot) (slices x.1.2) = value ∧
      ∀ rho, (tailClaims params output head claim middle low slot rho (slices x.1.2)).Holds
        x.1.2.start x.1.2.outputs) :
    PerfectlyComplete (closeTail params output head claim middle low slot value slices) relIn
      {pair | pair.1 ∈ outputLanguage shape F} := by
  rintro ⟨stmt, d⟩ w hin obs hobs
  have hfacts := h _ hin
  dsimp only at hfacts
  obtain ⟨hcheck, hgood⟩ := hfacts
  simp only [jointRun, closeTail, withInputOracles, jointRunAux_send, liftUnif_pure, pure_bind,
    jointRunAux_check, jointRunAux_challenge, jointRunAux_finish, simulateQ_bind, simulateQ_pure,
    support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop,
    VerifierComp.eval_monadPure, OracleMap.weaken, PrefixOf.map, OracleMap.comp, OracleMap.id,
    Function.comp_apply, List.all_nil, Bool.and_true, ite_true, support_simulateQ_liftChalMessage,
    support_drawRootChal, Set.mem_univ, true_and, hcheck, decide_true] at hobs
  obtain ⟨_, ⟨rho, rfl⟩, rfl⟩ := hobs
  exact ⟨rfl, hgood rho⟩

/-- **The tail is complete.** From the goal before the tail it outputs true openings. The
committed scalar must be zero for one segment. -/
theorem keccakTail_complete (hcommitted : ¬ 1 < shape.segments → committed = 0) :
    PerfectlyComplete (keccakTail params output head committed)
      {x | TailGoal params output head committed x.1.1 x.1.2}
      {pair | pair.1 ∈ outputLanguage shape F} := by
  refine complete_bind
    (relMid := fun state : LayerState shape F =>
      {x : (((Fin shape.middleRoundCount → F) × F) × (keccakTables shape F).Data) × Unit |
        MiddleGood params output head state x.1.2 x.1.1.1 x.1.1.2})
    (fun state => ?_) (fun state => ?_)
  · refine complete_const _ ?_ (sumcheckRounds_complete (B := keccakTables shape F) _ _
      (MiddleGood params output head state))
    rintro a d ⟨ha, hgoal⟩
    obtain rfl : a = state := ha
    exact tailGoal_middle params output head committed a hcommitted hgoal
  refine complete_bind
    (relMid := fun middle : (Fin shape.middleRoundCount → F) × F =>
      {x : ((Fin shape.middleCount → F) × (keccakTables shape F).Data) × Unit |
        WordGood params output head state middle.1 x.1.2 x.1.1})
    (fun middle => ?_) (fun middle => ?_)
  · refine complete_fix middle (fun _ hx => hx.1) (sendMiddleWord_complete head middle.1 middle.2
      _ (fun d words => WordGood params output head state middle.1 d words) ?_)
    rintro ⟨⟨a, d⟩, w⟩ ⟨ha, hgood⟩
    obtain rfl : a = middle := ha
    exact hgood
  refine complete_bind
    (relMid := fun words : Fin shape.middleCount → F =>
      {x : (((Fin 4 → F) × F) × (keccakTables shape F).Data) × Unit | LowGood params output head
        state (middleOpening params output middle.1 words) middle.1 x.1.2 x.1.1.1 x.1.1.2})
    (fun words => ?_) (fun words => ?_)
  · refine complete_const _ ?_ (sumcheckRounds_complete (B := keccakTables shape F) _ _
      (LowGood params output head state (middleOpening params output middle.1 words) middle.1))
    rintro a d ⟨ha, hgood⟩
    obtain rfl : a = words := ha
    exact hgood
  refine complete_bind
    (relMid := fun low : (Fin 4 → F) × F =>
      {x : (((Fin shape.slotLog → F) × F) × (keccakTables shape F).Data) × Unit | InputGood params
        output head state (middleOpening params output middle.1 words) middle.1 low.1 x.1.2 x.1.1.1
        x.1.1.2})
    (fun low => ?_) (fun low => ?_)
  · refine complete_const _ ?_ (sumcheckRounds_complete (B := keccakTables shape F) _ _
      (InputGood params output head state (middleOpening params output middle.1 words) middle.1
        low.1))
    rintro a d ⟨ha, hgood⟩
    obtain rfl : a = low := ha
    exact hgood
  refine complete_diag fun slot => complete_fix slot (fun _ hx => hx.1)
    (closeTail_complete params output head _ _ _ _ _ _ ?_)
  rintro ⟨⟨a, d⟩, w⟩ ⟨ha, hgood⟩
  obtain rfl : a = slot := ha
  exact hgood

end TailSteps

/-! ### The whole reduction -/

/-- **Completeness of the Keccak GKR oracle reduction.** The honest prover of `keccakGkr` makes
the verifier accept with true openings. The completeness error is zero.

The proof composes the head challenge, the committed scalar, the `depth` layers and the tail. The
relation before layer `k` is `LayerGoal`. `honestProver_spec` gives it before the first layer.
`crates/binary-jolt-keccak-gkr/src/backend.rs:243`, `GkrSchedule::prove_head` -/
theorem keccakGkr_complete : KeccakGkrComplete := by
  intro F _ _ _ params shape hcorrect htail oracle
  refine PerfectlyComplete.completeness ?_ oracle
  refine complete_bind
    (relMid := fun output : OutputClaim shape F =>
      {x : (HeadChallenges shape F × (keccakTables shape F).Data) × Unit |
        output.Holds params x.1.2.start x.1.2.outputs})
    (fun output => ?_) (fun output => ?_)
  · refine complete_fix output (fun _ hx => hx.1)
      (drawChallenge_complete
        (fun _ (d : (keccakTables shape F).Data) => output.Holds params d.start d.outputs) ?_)
    rintro ⟨⟨a, d⟩, w⟩ ⟨ha, hholds⟩ _
    obtain rfl : a = output := ha
    exact hholds
  refine complete_bind
    (relMid := fun head : HeadChallenges shape F =>
      {x : ((Fin shape.middleCount → F) × (keccakTables shape F).Data) × Unit |
        x.1.1 = (honestProver params output x.1.2).committed head ∧
        output.Holds params x.1.2.start x.1.2.outputs})
    (fun head => ?_) (fun head => ?_)
  · refine complete_fix head (fun _ hx => hx.1) (sendValues_complete _ _
      (fun words (d : (keccakTables shape F).Data) =>
        words = (honestProver params output d).committed head ∧
        output.Holds params d.start d.outputs) ?_)
    rintro ⟨⟨a, d⟩, w⟩ ⟨-, hholds⟩
    exact ⟨rfl, hholds⟩
  rintro ⟨committed, d⟩ w ⟨hc, hholds⟩
  have hzero : ¬ 1 < shape.segments → committedScalar shape committed = 0 := fun hs => by
    simp [committedScalar, hs]
  refine PerfectlyComplete.repeatUp (T := fun _ => LayerState shape F)
    (B := fun _ => keccakTables shape F) (W := fun _ => Unit)
    (p := fun _ => layerProtocolSpec params shape) shape.depth
    (fun k => {x | LayerGoal params output head (committedScalar shape committed) k x.1.1 x.1.2})
    (fun k => keccakLayer_complete params output head _ k)
    (complete_mono (keccakTail_complete params output head _ hzero) ?_ le_rfl)
    ((⟨0, firstClaim params output (committedScalar shape committed) head⟩ : LayerState shape F), d)
    w ?_
  · rintro ⟨⟨state, d⟩, w⟩ hgoal tail
    obtain ⟨claims, hclaims, hholds⟩ := hgoal.2 state.layers tail fun _ _ => rfl
    rw [restFrom_depth] at hclaims
    exact ⟨claims, hclaims, hholds⟩
  · dsimp only at hc
    subst hc
    refine ⟨fun _ _ => rfl, fun layers tail _ => ?_⟩
    rw [← restFrom_zero]
    exact honestProver_spec params output hcorrect htail d hholds (head, layers, tail)

end BinaryJoltQed.Piop.Keccak
