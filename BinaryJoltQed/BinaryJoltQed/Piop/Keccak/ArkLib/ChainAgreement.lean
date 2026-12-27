import BinaryJoltQed.Piop.Keccak.ArkLib.LayerAgreement

/-!
# The loop of Keccak GKR layers against `verifyChain`

The oracle reduction runs its `depth` layers as one loop, `Choreo.repeatUp`, followed by a tail.
This module proves that the loop accepts as the reference verifier `verifyChain` does. It decodes
the layer transcripts with `loopRounds` and each layer with `layerMessages` and
`layerChallenges`. The proof is one induction on the layer count, done in
`acceptedOutput_repeatUp`, and one layer at a time in `acceptedOutput_keccakLayerWith`.

## Main definitions

* `chainMessages`, `chainChallenges`: the decoded messages and challenges of every layer.

## Main statements

* `foldlM_map_claim`: a fold over layer states, read through their claims, is a fold over claims.
* `acceptedOutput_keccakLayers`: the loop of layers, then any tail that reads only the last claim,
  accepts as `verifyChain` followed by that tail.
-/

namespace BinaryJoltQed.Piop.Keccak

open Interactive Interaction Choreo PFunctor

variable {F : Type} [Field F] [DecidableEq F] (params : Params F) {shape : Shape}

/-- **A fold read through a projection.** Suppose one step `step` maps to `step'` after the
projection `proj`, and `none` stays `none`. Then the whole fold maps to the fold of `step'`.

The layer loop uses it with `proj` the claim of a layer state: the loop records challenges that
`verifyChain` does not keep. -/
theorem foldlM_map_claim {α β γ : Type} (proj : β → γ) (step : β → α → Option β)
    (step' : γ → α → Option γ) (h : ∀ y a, (step y a).map proj = step' (proj y) a) :
    ∀ (l : List α) (x : β), (l.foldlM step x).map proj = l.foldlM step' (proj x)
  | [], _ => rfl
  | a :: l, x => by
    simp only [List.foldlM_cons]
    rw [← h x a]
    cases step x a with
    | none => rfl
    | some y => exact foldlM_map_claim proj step step' h l y

/-- **A bind through a projection.** Binding a function of `proj y` is binding after mapping
`proj`. -/
theorem bind_eq_map_bind {β γ δ : Type} (proj : β → γ) (g : γ → Option δ) (o : Option β) :
    (o >>= fun y => g (proj y)) = o.map proj >>= g := by
  cases o <;> rfl

/-- **The messages of every layer** of a loop transcript `tr`, as `layerMessages` decodes them.
`crates/binary-jolt-keccak-gkr/src/verify.rs:383`, `advance_layer` -/
def chainMessages {q : OracleProtocolSpec}
    (tr : OracleTranscript
      (repeatProtocolSpec (fun _ => layerProtocolSpec params shape) shape.depth q))
    (k : Fin shape.depth) : LayerMessages shape F params.rmfe.productBits :=
  layerMessages params ((loopRounds (layerProtocolSpec params shape) shape.depth q tr).1 k)

/-- **The challenges of every layer** of a loop transcript `tr`, as `layerChallenges` decodes
them. Each product point lies in `params.productPoints`.
`crates/binary-jolt-keccak-gkr/src/verify.rs:383`, `advance_layer` -/
def chainChallenges {q : OracleProtocolSpec}
    (tr : OracleTranscript
      (repeatProtocolSpec (fun _ => layerProtocolSpec params shape) shape.depth q))
    (k : Fin shape.depth) : LayerChallenges shape F :=
  layerChallenges params ((loopRounds (layerProtocolSpec params shape) shape.depth q tr).1 k)

/-- **One layer, read through the claims.** The claim of the accepted layer state is the claim
that `verifyLayer` returns. -/
theorem acceptedOutput_keccakLayerWith_claim (k : Fin shape.depth)
    (honest : LayerState shape F → KeccakTables → LayerProver shape F params.rmfe.productBits)
    (state : LayerState shape F) (d) (tr : OracleTranscript (layerProtocolSpec params shape)) :
    (acceptedOutput ((keccakLayerWith params k honest state).eval d tr)).map LayerState.claim =
      verifyLayer params k state.claim (layerMessages params tr) (layerChallenges params tr) := by
  rw [acceptedOutput_keccakLayerWith, Option.map_map]
  exact Option.map_id'

/-- **The loop of layers accepts as `verifyChain`.** Run the `depth` layers of the oracle
reduction from the layer state `start`, then a tail `tail`. Suppose the tail accepts as `finish`
on the claim of its input state. Then the whole loop accepts as follows. `verifyChain` runs from
the claim of `start` on the decoded layers, and `finish` runs on its claim and the tail
transcript.

Read `honest` as the layer provers; they change only the prover's messages. The premise on
`tail` is there because the loop records the layer challenges in its state, and `verifyChain`
keeps only the claim.
`crates/binary-jolt-keccak-gkr/src/verify.rs:255`, `verify` -/
theorem acceptedOutput_keccakLayers {Out : OracleBundle} {R StmtOut : Type}
    {q : OracleProtocolSpec}
    (honest : Fin shape.depth → LayerState shape F → KeccakTables →
      LayerProver shape F params.rmfe.productBits)
    (tail : LayerState shape F →
      Choreo .oracle (.base (keccakTables shape F)) Out Unit R StmtOut q)
    (finish : Claim shape F → OracleTranscript q → Option StmtOut)
    (htail : ∀ x d tr, acceptedOutput ((tail x).eval d tr) = finish x.claim tr)
    (start : LayerState shape F) (d)
    (tr : OracleTranscript
      (repeatProtocolSpec (fun _ => layerProtocolSpec params shape) shape.depth q)) :
    acceptedOutput ((repeatUp (T := fun _ => LayerState shape F)
        (B := fun _ => keccakTables shape F) (W := fun _ => Unit)
        (p := fun _ => layerProtocolSpec params shape) shape.depth
        (fun k => keccakLayerWith params k (honest k)) tail start).eval d tr) =
      verifyChain params start.claim (chainMessages params tr) (chainChallenges params tr) >>=
        fun claim =>
          finish claim (loopRounds (layerProtocolSpec params shape) shape.depth q tr).2 := by
  have key := foldlM_map_claim LayerState.claim
    (fun y k => acceptedOutput ((keccakLayerWith params k (honest k) y).eval d
      ((loopRounds (layerProtocolSpec params shape) shape.depth q tr).1 k)))
    (fun c k => verifyLayer params k c (chainMessages params tr k) (chainChallenges params tr k))
    (fun y k => acceptedOutput_keccakLayerWith_claim params k (honest k) y d _)
    (List.finRange shape.depth) start
  refine (acceptedOutput_repeatUp (layerProtocolSpec params shape) shape.depth
    (fun k => keccakLayerWith params k (honest k)) tail
    (fun k state t => acceptedOutput ((keccakLayerWith params k (honest k) state).eval d t))
    (fun state t => finish state.claim t)
    (fun k state d' t => by rw [acceptedOutput_keccakLayerWith, acceptedOutput_keccakLayerWith])
    htail start d tr).trans ?_
  unfold verifyChain
  rw [← key]
  exact bind_eq_map_bind LayerState.claim
    (fun claim => finish claim (loopRounds (layerProtocolSpec params shape) shape.depth q tr).2) _

end BinaryJoltQed.Piop.Keccak
