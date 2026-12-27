import BinaryJoltQed.Piop.Keccak.ArkLib.Sound.Steps

/-!
# The errors of the Keccak GKR along one execution

An execution of the reduction is one path through its protocol. The round-by-round errors
`keccakGkrRoundError` charge each challenge on the path. This file shows that they sum to at
most `reductionError`, the error of the older soundness proof of the same protocol.

Every phase charges the same error at each of its challenges. The sum along a phase is then the
number of its challenges times that error. The head has one challenge, a run of `n` rounds has
`n`, and each closing part has one.

## Main results

* `layer_pathError_le`: along a layer the errors sum to at most `layerError`.
* `tail_pathError_le`: along the tail the errors sum to at most `tailError`.
* `keccakGkr_pathError_le`: the statement `KeccakGkrPathErrorLe`.
-/

namespace BinaryJoltQed.Piop.Keccak

open Interactive Interaction PFunctor FreeM Choreo
open scoped ENNReal

section Counting

variable {F : Type}

/-- **One challenge.** A single draw charges its error `c` once along every path. -/
theorem draw_pathError (C : Type) (c : ℝ≥0∞) (path : Path (drawProtocolSpec C)) :
    ∑ _node ∈ challengeNodesOn oracleRoles (drawProtocolSpec C) path, c = c := by
  obtain ⟨_, ⟨⟩⟩ := path
  rw [sum_challengeNodesOn_receiver (h := rfl), challengeNodesOn_pure, Finset.sum_empty, add_zero]

/-- **A message, then one challenge.** The draw after the message charges its error `c` once
along every path. The opening and the close of a layer, and the close of the tail, have this
form. -/
theorem messageDraw_pathError (X C : Type) (c : ℝ≥0∞)
    (path : Path (OracleProtocolSpec.message X fun _ => drawProtocolSpec C)) :
    ∑ _node ∈ challengeNodesOn oracleRoles
      (OracleProtocolSpec.message X fun _ => drawProtocolSpec C) path, c = c := by
  obtain ⟨_, _, ⟨⟩⟩ := path
  rw [sum_challengeNodesOn_sender (h := rfl), sum_challengeNodesOn_receiver (h := rfl),
    challengeNodesOn_pure, Finset.sum_empty, add_zero]

/-- One sum-check round has one challenge on every path. -/
theorem round_card (M : Type) (path : Path (roundProtocolSpec M F)) :
    (challengeNodesOn oracleRoles (roundProtocolSpec M F) path).card = 1 := by
  have h : ∑ _node ∈ challengeNodesOn oracleRoles (roundProtocolSpec M F) path, (1 : ℝ≥0∞) = 1 :=
    messageDraw_pathError M F 1 path
  rw [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

/-- A run of `n` sum-check rounds has at most `n` challenges on every path. -/
theorem rounds_card (M : Type) (n : ℕ) (path : Path (roundsProtocolSpec M F n)) :
    (challengeNodesOn oracleRoles (roundsProtocolSpec M F n) path).card ≤ n :=
  (card_challengeNodesOn_repeatProtocolSpec_le n OracleProtocolSpec.done (fun _ => 1) 0
    (fun _ path => (round_card M path).le) (fun path => by simp) path).trans_eq (by simp)

/-- **A run of rounds.** If each of `n` rounds charges `c` at its challenge, the errors sum to at
most `n * c` along every path. -/
theorem rounds_pathError_le (M : Type) (n : ℕ) (c : ℝ≥0∞)
    (path : Path (roundsProtocolSpec M F n)) :
    ∑ _node ∈ challengeNodesOn oracleRoles (roundsProtocolSpec M F n) path, c ≤ n * c := by
  rw [Finset.sum_const, nsmul_eq_mul]
  gcongr
  exact_mod_cast rounds_card M n path

end Counting

variable {F : Type} [Field F] [Fintype F]

omit [Field F] in
/-- **The errors along a layer.** Along every path of a layer, the errors `layerRoundError` sum
to at most `layerError`. The product point `s` costs its share once. The `layerRounds` pack,
segment and position rounds cost `3 / |F|` each, and `β` costs `2 / |F|`.
`crates/binary-jolt-keccak/src/schedule.rs:67`, `challenge_policy` -/
theorem layer_pathError_le (params : Params F) (shape : Shape)
    (path : Path (layerProtocolSpec params shape)) :
    ∑ node ∈ challengeNodesOn oracleRoles (layerProtocolSpec params shape) path,
        layerRoundError params shape node ≤ layerError params shape := by
  simp only [layerRoundError, sum_challengeNodesOn_combineDraw]
  refine (add_le_add (messageDraw_pathError _ _ _ _).le (add_le_add
    (rounds_pathError_le _ _ _ _) (add_le_add (rounds_pathError_le _ _ _ _)
      (messageDraw_pathError _ _ _ _).le))).trans_eq ?_
  simp only [layerError, Shape.layerRounds, fieldShare, div_eq_mul_inv]
  push_cast
  ring

omit [Field F] in
/-- **The errors along the tail.** Along every path of the tail, the errors `tailRoundError` sum
to at most `tailError`. Each middle, low and input slot round costs `2 / |F|`. The middle word
costs nothing, and `ρ` costs `6 / |F|`.
`crates/binary-jolt-keccak/src/schedule.rs:67`, `challenge_policy` -/
theorem tail_pathError_le (shape : Shape) (path : Path (tailProtocolSpec shape F)) :
    ∑ node ∈ challengeNodesOn oracleRoles (tailProtocolSpec shape F) path,
        tailRoundError shape node ≤ tailError F shape := by
  simp only [tailRoundError, sum_challengeNodesOn_combineDraw, Finset.sum_const_zero, zero_add]
  refine (add_le_add (rounds_pathError_le _ _ _ _) (add_le_add (rounds_pathError_le _ _ _ _)
    (add_le_add (rounds_pathError_le _ _ _ _) (messageDraw_pathError _ _ _ _).le))).trans_eq ?_
  simp only [tailError, fieldShare, div_eq_mul_inv]
  push_cast
  ring

/-- **The errors of one execution of the Keccak GKR.** The statement `KeccakGkrPathErrorLe`
holds. The head costs `(segLog + 10) / |F|` and the committed scalar nothing. Each of the
`depth` layers costs at most `layerError`, by `layer_pathError_le`, and the tail at most
`tailError`, by `tail_pathError_le`. The sum is `reductionError`.
`crates/binary-jolt-keccak/src/schedule.rs:67`, `challenge_policy` -/
theorem keccakGkr_pathError_le : KeccakGkrPathErrorLe := by
  intro F _ _ params shape path
  simp only [keccakGkrRoundError, sum_challengeNodesOn_combineDraw, Finset.sum_const_zero,
    zero_add]
  refine (add_le_add (draw_pathError _ _ _).le
    (sum_challengeNodesOn_repeatNodes_le shape.depth _ _ _ (fun _ => layerError params shape)
      (tailError F shape) (fun _ => layer_pathError_le params shape)
      (tail_pathError_le shape) _)).trans_eq ?_
  simp only [reductionError, chainError, fieldShare, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

end BinaryJoltQed.Piop.Keccak
