import BinaryJoltQed.Piop.Binary.Proofs.PortExit.AfterJoin
import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.BytecodeRows
import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.DrawCounts
import BinaryJoltQed.Piop.Composition.Full.Interface.Host.OuterPricing

/-!
# Exact pricing of the memory stream's image, advice and value batches

After the read batch, Rust's memory stream runs three batches, in this order
(`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:57`, `:65`, `:87`):

1. the image reduction, for a committed program (`MemoryStream.imageSpec`);
2. the advice reduction, when the proof starts from genesis with advice
   (`MemoryStream.adviceSpec`);
3. `memory.value`, with or without pair writes (`MemoryStream.valueSpec`).

Continuation requests run between the advice and value batches in Rust
(`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:70-80`). Without a
continuation block they read and draw nothing
(`crates/binary-jolt-verifier/src/continuation.rs:307`), and the full configuration runs from
genesis.

Each batch's ledger rows price its protocol exactly: every path takes as many priced draws as
the rows have ledger nodes. The off case of a gated batch is empty on both sides.

## Main results

* `imageEvents_exactlyPricedBy`: the image rows price the image step.
* `adviceEvents_exactlyPricedBy`: the advice rows price the advice step.
* `valueEvents_exactlyPricedBy`: the value rows price `memory.value`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor
open Verifier.Transcript (F128)
open Ledger (group)
open Ledger.Full (FullShape lift)

/-! ### The image reduction -/

/-- **The image batch takes $4 + m$ nodes** for $2^m$ image rows: the batching coefficient, one
node per round over the $2 + m$ word variables and the column point. The prover's claim and
values take none.
`crates/binary-jolt-verifier/src/stages/memory/image/verify.rs::verify_stream` -/
theorem imageSpec_pricedByNodeCount (s : MemoryStream.StreamConfig) :
    PricedByNodeCount (4 + s.imageRowBits) (MemoryStream.imageSpec s true) := by
  have batch := PricedByNodeCount.message (X := F128) fun _ =>
    (hostBatch_pricedByNodeCount (Memory.Image.imageNativeShape s.imageShape) [] Nat.one_pos).append
      fun _ => PricedByNodeCount.vector F128 8 PricedByNodeCount.done
  have rounds : Hosted.hostRounds (Memory.Image.imageNativeShape s.imageShape) [] =
      2 + s.imageRowBits := rfl
  refine (batch.append (q := fun _ => OracleProtocolSpec.done)
    fun _ => PricedByNodeCount.done).congr ?_
  rw [rounds]
  simp only [OfNat.ofNat_ne_zero, ite_false, Nat.add_zero]
  omega

/-- **The image rows of a committed program have $2 + w$ nodes** for $2^w$ image words: the
batching draw, one node per round and the column point. The absorbs and the exit have none. -/
theorem length_ledgerNodes_imageEvents (full : FullShape) (committed : full.base.committed = true) :
    (ledgerNodes (lift full.base.imageEvents)).length = 2 + full.base.logImageWords := by
  have absorb : (ledgerNodes (lift [.absorb .imageClaim])).length = 0 := rfl
  have rounds : (ledgerNodes (lift (Ledger.Epoch1.sumcheck ⟨.image, .binary,
      full.base.logImageWords, 2, [], [], []⟩))).length = full.base.logImageWords := by
    rw [length_ledgerNodes_lift_sumcheck, length_hostedDegrees]
    rfl
  have exit : (ledgerNodes (lift (full.base.exit .image))).length = 0 := rfl
  have columns : (ledgerNodes (lift (Ledger.Epoch1.draw (.staticColumns .image) (.phase 1)
      [group (.columnPoint 8) 0]))).length = 1 := by
    rw [length_ledgerNodes_lift_draw _ _ rfl, coordinates_group]
    rfl
  unfold Ledger.Epoch1.ReplayShape.imageEvents
  rw [ite_eq_left committed]
  simp only [Ledger.Full.lift_append, ledgerNodes_append, List.length_append]
  rw [absorb, length_ledgerNodes_plainLinear, rounds, exit, columns]
  simp only [one_ne_zero, ite_false]
  omega

/-- **The image rows price the image step.** A committed program has image rows and runs the
image batch; a public program has neither. The rows price the batch exactly when the ledger's
image exponent is the batch's: $2^w$ words in $2^m$ rows of four, $w = 2 + m$.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (the call of
`memory_image::verify::verify_stream`) -/
theorem imageEvents_exactlyPricedBy (full : FullShape) (s : MemoryStream.StreamConfig)
    (hasImage : Bool) (gate : hasImage = full.base.committed)
    (words : hasImage = true → full.base.logImageWords = 2 + s.imageRowBits) :
    ExactlyPricedBy (lift full.base.imageEvents) (MemoryStream.imageSpec s hasImage) := by
  cases hasImage with
  | false =>
    unfold Ledger.Epoch1.ReplayShape.imageEvents
    rw [← gate, ite_eq_right Bool.false_ne_true]
    exact exactlyPricedBy_done
  | true =>
    refine imageSpec_pricedByNodeCount s _ ?_
    rw [length_ledgerNodes_imageEvents full gate.symm, words rfl]
    omega

/-! ### The advice reduction -/

/-- **The advice batch takes $w + 1$ nodes** for $2^w$ advice words: one per round and the
column point. The evaluation and the column values take none.
`crates/binary-jolt-verifier/src/advice/reduction.rs::verify_stream` -/
theorem adviceSpec_pricedByNodeCount (s : MemoryStream.StreamConfig) :
    PricedByNodeCount (s.checked.toConfig.region.logWords + 1)
      (MemoryStream.adviceSpec s true) := by
  have rounds := PricedByNodeCount.repeatDown
    (fun _ => Memory.Bytecode.quadraticCodec.roundProtocolSpec) (fun _ => 1)
    (fun _ => PricedByNodeCount.message fun _ =>
      PricedByNodeCount.challenge (not_subsingleton F128) PricedByNodeCount.done)
    s.checked.toConfig.region.logWords PricedByNodeCount.done
  have batch := PricedByNodeCount.message (X := F128) fun _ => rounds.append fun _ =>
    PricedByNodeCount.message (X := Fin 256 → F128) fun _ =>
      PricedByNodeCount.vector F128 8 PricedByNodeCount.done
  exact (batch.append (q := fun _ => OracleProtocolSpec.done)
    fun _ => PricedByNodeCount.done).congr (by simp)

/-- **The advice rows have $w + 1$ nodes**: one per round and the column point. The absorbs and
the terminal check have none. -/
theorem length_ledgerNodes_adviceReduction (advice : Ledger.Full.AdviceShape) :
    (ledgerNodes advice.reductionEvents).length = advice.logWords + 1 := by
  have rounds : (ledgerNodes (Ledger.Full.sumcheck
      ⟨.advice, List.replicate advice.logWords 2⟩)).length = advice.logWords := by
    unfold Ledger.Full.sumcheck
    split
    · rename_i empty
      rw [List.isEmpty_iff, List.replicate_eq_nil_iff] at empty
      rw [empty]
      rfl
    · simp [ledgerNodes, Ledger.Full.Event.nodes, Ledger.Full.Window.nodes]
  have columns := ledgerNodes_draw_length .adviceColumns (guard := .plain)
    (group (.columnPoint 8) 0) rfl
  rw [coordinates_group] at columns
  have absorb : ∀ rest, ledgerNodes (.absorb .adviceEvaluation :: rest) = ledgerNodes rest :=
    fun _ => rfl
  have closing : (ledgerNodes [.check .adviceTerminal, .absorb .adviceColumns]).length = 0 := rfl
  unfold Ledger.Full.AdviceShape.reductionEvents
  rw [ledgerNodes_append, ledgerNodes_append, absorb, List.length_append, List.length_append,
    rounds, closing, columns]
  rfl

/-- **The advice rows price the advice step.** The advice batch runs exactly when the ledger
lists advice, and the rows price it exactly when the ledger's advice word exponent is the
batch's.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (the call of
`advice::reduction::verify_stream`) -/
theorem adviceEvents_exactlyPricedBy (full : FullShape) (s : MemoryStream.StreamConfig)
    (hasAdvice : Bool) (gate : hasAdvice = full.advice.isSome)
    (words : ∀ advice ∈ full.advice, advice.logWords = s.checked.toConfig.region.logWords) :
    ExactlyPricedBy full.adviceEvents (MemoryStream.adviceSpec s hasAdvice) := by
  unfold FullShape.adviceEvents
  cases advice : full.advice with
  | none =>
    rw [advice] at gate
    subst gate
    exact exactlyPricedBy_done
  | some shape =>
    rw [advice] at gate
    subst gate
    refine adviceSpec_pricedByNodeCount s _ ?_
    rw [Option.map_some, Option.getD_some, length_ledgerNodes_adviceReduction,
      words shape (Option.mem_def.2 advice)]

/-! ### `memory.value` -/

/-- The two coefficient pairs of the value batch each take one node. -/
theorem coefficientPair_pricedByNodeCount :
    PricedByNodeCount 1 Memory.Value.coefficientPairProtocolSpec :=
  (PricedByNodeCount.vector F128 2 PricedByNodeCount.done).congr rfl

/-- **The value batch takes $2 + t$ nodes**, with or without pair writes: the two coefficient
pairs and one node per round. The values after the rounds take none.
`crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::verify_stream` -/
theorem valueSpec_pricedByNodeCount (s : MemoryStream.StreamConfig) (pair : Bool) :
    PricedByNodeCount (2 + s.value.logT) (MemoryStream.valueSpec s pair) := by
  have rounds := PricedByNodeCount.repeatDown
    (fun _ => Memory.Value.quarticCodec.roundProtocolSpec) (fun _ => 1)
    (fun _ => PricedByNodeCount.message fun _ =>
      PricedByNodeCount.challenge (not_subsingleton F128) PricedByNodeCount.done)
    s.value.logT PricedByNodeCount.done
  have count : 1 + (1 + (((List.range s.value.logT).map fun _ => 1).sum + 0 + 0)) =
      2 + s.value.logT := by
    simp
    omega
  cases pair with
  | false =>
    have values : PricedByNodeCount 0 (Memory.Value.valuesProtocolSpec s.value.portCount) := by
      iterate 5 refine PricedByNodeCount.message fun _ => ?_
      exact PricedByNodeCount.done
    exact (coefficientPair_pricedByNodeCount.append fun _ =>
      coefficientPair_pricedByNodeCount.append fun _ => rounds.append fun _ => values).congr count
  | true =>
    have values : PricedByNodeCount 0
        (Memory.Value.pairValuesProtocolSpec s.value.portCount) := by
      iterate 7 refine PricedByNodeCount.message fun _ => ?_
      exact PricedByNodeCount.done
    exact ((coefficientPair_pricedByNodeCount.append fun _ =>
      coefficientPair_pricedByNodeCount.append fun _ => rounds.append fun _ => values).append
        (q := fun _ => OracleProtocolSpec.done) fun _ => PricedByNodeCount.done).congr count

/-- **The value rows have $2 + t$ nodes**: the two coefficient draws and one node per round. -/
theorem length_ledgerNodes_valueEvents (full : FullShape) :
    (ledgerNodes (lift full.base.valueEvents)).length = 2 + full.base.logT := by
  have rounds : (ledgerNodes (lift (Ledger.Epoch1.sumcheck ⟨.value, .binary,
      full.base.logT, 4, [], [], []⟩))).length = full.base.logT := by
    rw [length_ledgerNodes_lift_sumcheck, length_hostedDegrees]
    rfl
  have exit : (ledgerNodes (lift (full.base.exit .value))).length = 0 := rfl
  unfold Ledger.Epoch1.ReplayShape.valueEvents
  simp only [Ledger.Full.lift_append, ledgerNodes_append, List.length_append]
  rw [length_ledgerNodes_plainLinear, length_ledgerNodes_plainLinear, rounds, exit]
  rfl

/-- **The value rows price `memory.value`**, with or without pair writes, when the ledger's
trace exponent is the batch's.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (the call of
`memory_value::verify::verify_stream`) -/
theorem valueEvents_exactlyPricedBy (full : FullShape) (s : MemoryStream.StreamConfig)
    (pair : Bool) (time : s.value.logT = full.base.logT) :
    ExactlyPricedBy (lift full.base.valueEvents) (MemoryStream.valueSpec s pair) :=
  valueSpec_pricedByNodeCount s pair _ (by rw [length_ledgerNodes_valueEvents, time])

end BinaryJoltQed.Piop.Composition.Full
