import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.FrontRows
import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.ProductExchanges
import BinaryJoltQed.Piop.Composition.Full.Interface.Host.GapPricing
import BinaryJoltQed.Piop.Composition.Full.Interface.Host.StreamBatches
import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.JoinRows
import BinaryJoltQed.Piop.Memory.Read.Proofs.Epoch1.Plan

/-!
# Exact pricing of the memory stream

After the cycle stage, Rust runs the memory stream as one step at `memory.read`
(`crates/binary-jolt-verifier/src/verifier.rs:140-141`). It runs four batches in this order
(`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:45`, `:57`, `:65`, `:87`):

1. the read batch, with the register pair reads (`Memory.Read.pairReadProtocolSpec`);
2. the image reduction of a committed program (`MemoryStream.imageSpec`);
3. the advice reduction when the proof starts from genesis with advice
   (`MemoryStream.adviceSpec`);
4. `memory.value` (`MemoryStream.valueSpec`).

The ledger's rows of the stream (`FullShape.memoryStreamRows`) are the rows of these four
batches in the same order. Each batch's rows price its protocol exactly: every path of the
protocol takes as many priced draws as the rows have ledger nodes. This file proves it for the
read batch, and `StreamBatches` for the other three. The rows then price the four batches run
one after another (`memoryStreamRows_exactlyPricedBy`), and so the step after the
join of the full configuration (`memoryStreamRows_exactlyPricedBy_streamAfter`).

Each batch's statement needs the ledger's dimensions to be the protocol's: the RAM and trace
exponents, the image and advice word exponents, and the two gates (`StreamShapeMatches`).

## Main definitions

* `StreamShapeMatches`: the ledger's dimensions are those of the stream's batches.
* `streamSegments`: the rows and protocol of each batch, in Rust's order.

## Main results

* `readEvents_exactlyPricedBy`: the read batch's rows price the pair read batch.
* `memoryStreamRows_exactlyPricedBy`: the stream's rows price the four batches in turn.
* `memoryStreamRows_exactlyPricedBy_streamAfter`: they price the full configuration's step
  after the join.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor
open Verifier.Transcript (F128)
open Ledger (ChallengeGroup group)
open Ledger.Epoch1 (coordinates)
open Ledger.Full (FullShape lift)
open Memory.Read (ReadConfig PortPlan portComparisons pairReadProtocolSpec ProtectionDraw)

/-! ### Challenges with many values -/

/-- A pair whose second part has many values has many values. -/
theorem not_subsingleton_prod_right {A B : Type} [Nonempty A] (h : ¬ Subsingleton B) :
    ¬ Subsingleton (A × B) := fun single => h ⟨fun x y => by
  obtain ⟨a⟩ := ‹Nonempty A›
  exact congrArg Prod.snd (single.elim (a, x) (a, y))⟩

/-- A pair whose first part has many values has many values. -/
theorem not_subsingleton_prod_left {A B : Type} [Nonempty B] (h : ¬ Subsingleton A) :
    ¬ Subsingleton (A × B) := fun single => h ⟨fun x y => by
  obtain ⟨b⟩ := ‹Nonempty B›
  exact congrArg Prod.fst (single.elim (x, b) (y, b))⟩

/-! ### The read batch -/

/-- **The protection draw has many values**: it always contains the protection coefficient
$\gamma_p$.
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::RamProtection::draw` -/
theorem protectionDraw_not_subsingleton (a : ℕ) :
    ∀ plan : PortPlan, ¬ Subsingleton (ProtectionDraw a plan)
  | [] => not_subsingleton F128
  | _ :: _ => not_subsingleton_prod_right (not_subsingleton_prod_left (not_subsingleton F128))

/-- **Prover values take no node.** -/
theorem messages_pricedByNodeCount :
    ∀ n, PricedByNodeCount 0 (Memory.Read.messagesProtocolSpec n)
  | 0 => PricedByNodeCount.done
  | n + 1 => PricedByNodeCount.message fun _ =>
    (messages_pricedByNodeCount n).append fun _ => PricedByNodeCount.done

/-- **The pair read batch takes $3 + a + t$ nodes** when no port family compares: the output
draw with the six register coefficients, the protection draw, the batching coefficients and one
node per round. The values after the rounds take none.
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::verify_stream` -/
theorem pairRead_pricedByNodeCount (plan : PortPlan) (cmp : portComparisons plan = [])
    (a t : ℕ) : PricedByNodeCount (3 + (a + t)) (pairReadProtocolSpec plan a t) := by
  unfold pairReadProtocolSpec
  rw [cmp]
  have values : PricedByNodeCount 0 (Memory.Read.pairReadValuesProtocolSpec plan) := by
    iterate 11 refine PricedByNodeCount.message fun _ => ?_
    exact (messages_pricedByNodeCount _).append fun _ => PricedByNodeCount.done
  have rounds := (scheduledRounds_pricedByNodeCount 4
    (Hosted.degreeLeftOf (Memory.Read.pairDegreeSchedule a t)) (a + t)).append fun _ => values
  have after := PricedByNodeCount.challenge (protectionDraw_not_subsingleton a plan)
    (PricedByNodeCount.vector F128 3 rounds)
  have output : ¬ Subsingleton (Memory.Read.PairOutputDraw a []) :=
    not_subsingleton_prod_right (not_subsingleton_prod_left fun single =>
      absurd ((subsingleton_vector_iff F128 3).1 single) (by decide))
  refine (PricedByNodeCount.challenge output
    (PricedByNodeCount.append (p := Memory.Read.pairComparisonsProtocolSpec [])
      PricedByNodeCount.done fun _ => after)).congr ?_
  simp only [ite_false, Nat.add_zero, Nat.zero_add, OfNat.ofNat_ne_zero]
  omega

/-- **The read batch's rows have $3 + a + t$ nodes**: the output draw, the protection draw, the
batching draw and one node per round. With pair reads the register member has $5 + t$ rounds,
no more than the batch's $a + t$ since $a \ge 5$.
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::finish_read` -/
theorem length_ledgerNodes_readEvents (full : FullShape) (ram : 5 ≤ full.base.logKRam) :
    (ledgerNodes full.readEvents).length = 3 + (full.base.logKRam + full.base.logT) := by
  have outputDraw : (ledgerNodes (lift (Ledger.Epoch1.draw .output (.phase 1)
      [group (.point full.base.logKRam) 0 ++
        group (.linear (3 + 3 * full.base.pairReads.toNat)) 1]))).length = 1 := by
    rw [length_ledgerNodes_lift_draw _ _ rfl, coordinates_append, coordinates_group,
      coordinates_group]
    exact ite_eq_right (by simp only [Ledger.GroupKind.len]; omega)
  have protect : (ledgerNodes (lift
      (if full.ports.isEmpty && full.base.crossings.isEmpty then
        Ledger.Epoch1.plainLinear .readProtection 1
      else Ledger.Epoch1.draw .ramProtect (.phase 1) [full.protectGroups]))).length = 1 := by
    split
    · rw [length_ledgerNodes_plainLinear]
      rfl
    · rw [length_ledgerNodes_lift_draw _ _ rfl, FullShape.protectGroups, Ledger.ramProtectGroups,
        coordinates_append, coordinates_append, coordinates_group]
      exact ite_eq_right (by simp only [Ledger.GroupKind.len]; omega)
  have rounds : (ledgerNodes (lift (Ledger.Epoch1.sumcheck ⟨.read, .binary,
      full.base.logKRam + full.base.logT, 3, full.base.readMembers, [], []⟩))).length =
      full.base.logKRam + full.base.logT := by
    rw [length_ledgerNodes_lift_sumcheck, length_hostedDegrees]
    unfold Ledger.Epoch1.ReplayShape.readMembers
    split
    · simp only [List.foldr_cons, List.foldr_nil, List.length_replicate]
      omega
    · rfl
  have exit : (ledgerNodes (lift (full.base.exit .read))).length = 0 := rfl
  unfold FullShape.readEvents
  simp only [Ledger.Full.lift_append, ledgerNodes_append, List.length_append]
  rw [outputDraw, protect, length_ledgerNodes_plainLinear, rounds, exit]
  rfl

/-- **The read batch's rows price the pair read batch.** The full configuration's read batch
runs over the port plan of an epoch-1 read plan, in which no family compares
(`Memory.Read.Epoch1.portComparisons_toPortPlan`). The ledger's rows of `memory.read` price it
exactly when the ledger's RAM and trace exponents are the batch's.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (the call of
`memory_read::verify::verify_stream`) -/
theorem readEvents_exactlyPricedBy (full : FullShape) (plan : Memory.Read.Epoch1.ReadPlan)
    (config : ReadConfig) (ram : full.base.logKRam = config.logKRam)
    (time : full.base.logT = config.logT) :
    ExactlyPricedBy full.readEvents
      (pairReadProtocolSpec plan.toPortPlan config.logKRam config.logT) := by
  refine pairRead_pricedByNodeCount _ (Memory.Read.Epoch1.portComparisons_toPortPlan plan) _ _
    _ ?_
  rw [length_ledgerNodes_readEvents full (by rw [ram]; exact config.ramBound), ram, time]

/-! ### The memory stream -/

/-- **The ledger's dimensions are those of the memory stream's batches.** The RAM and trace
exponents are the read batch's, and the value batch has the same trace exponent. The image batch
runs exactly for a committed program, with $2 + m$ word variables over $2^m$ rows. The advice
batch runs exactly when the ledger lists advice, with the ledger's word exponent. -/
structure StreamShapeMatches (full : FullShape) (s : MemoryStream.StreamConfig)
    (config : ReadConfig) (hasImage hasAdvice : Bool) : Prop where
  /-- The RAM exponent is the read batch's. -/
  ram : full.base.logKRam = config.logKRam
  /-- The trace exponent is the read batch's. -/
  time : full.base.logT = config.logT
  /-- The image batch runs exactly for a committed program. -/
  image : hasImage = full.base.committed
  /-- The image words are four per image row. -/
  imageWords : hasImage = true → full.base.logImageWords = 2 + s.imageRowBits
  /-- The advice batch runs exactly when the ledger lists advice. -/
  advice : hasAdvice = full.advice.isSome
  /-- The advice word exponent is the batch's. -/
  adviceWords : ∀ advice ∈ full.advice, advice.logWords = s.checked.toConfig.region.logWords
  /-- The value batch's trace exponent is the ledger's. -/
  valueTime : s.value.logT = full.base.logT

section Stream

variable (full : FullShape) (s : MemoryStream.StreamConfig) (config : ReadConfig)
  (plan : Memory.Read.Epoch1.ReadPlan) (hasImage hasAdvice pair : Bool)

/-- **The rows and protocol of each batch of the memory stream, in Rust's order**: the read
batch, the image batch, the advice batch and `memory.value`.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
def streamSegments : List (List Ledger.Full.Event × OracleProtocolSpec) :=
  [(full.readEvents, pairReadProtocolSpec plan.toPortPlan config.logKRam config.logT),
    (lift full.base.imageEvents, MemoryStream.imageSpec s hasImage),
    (full.adviceEvents, MemoryStream.adviceSpec s hasAdvice),
    (lift full.base.valueEvents, MemoryStream.valueSpec s pair)]

/-- **In Rust's order, the segments' rows are the rows of the memory stream.** -/
theorem memoryStreamRows_eq_streamSegments :
    FullShape.memoryStreamRows full =
      (streamSegments full s config plan hasImage hasAdvice pair).flatMap Prod.fst := by
  simp only [streamSegments, FullShape.memoryStreamRows, FullShape.memoryValueRows,
    List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.append_nil]

variable {full s config hasImage hasAdvice}

/-- **The rows of the memory stream price its four batches run one after another**, when the
ledger's dimensions are the batches'.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` (the call of
`memory::stream::verify`) -/
theorem memoryStreamRows_exactlyPricedBy
    (same : StreamShapeMatches full s config hasImage hasAdvice) :
    ExactlyPricedBy (FullShape.memoryStreamRows full)
      (appendAll ((streamSegments full s config plan hasImage hasAdvice pair).map Prod.snd)
        OracleProtocolSpec.done) := by
  rw [memoryStreamRows_eq_streamSegments full s config plan hasImage hasAdvice pair]
  refine exactlyPricedBy_appendAll _ fun x mem => ?_
  simp only [streamSegments, List.mem_cons, List.mem_nil_iff, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact readEvents_exactlyPricedBy full plan config same.ram same.time
  · exact imageEvents_exactlyPricedBy full s hasImage same.image same.imageWords
  · exact adviceEvents_exactlyPricedBy full s hasAdvice same.advice same.adviceWords
  · exact valueEvents_exactlyPricedBy full s pair same.valueTime

/-- **The rows of the memory stream price the full configuration's step after the join**: the
pair read batch, then the memory stream of image, advice and value batches
(`Binary.streamAfterSpec`), when the ledger's dimensions are the batches'.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` (the call of
`memory::stream::verify`) -/
theorem memoryStreamRows_exactlyPricedBy_streamAfter
    (same : StreamShapeMatches full s config hasImage hasAdvice) :
    ExactlyPricedBy (FullShape.memoryStreamRows full)
      (Binary.streamAfterSpec s config plan.toPortPlan hasImage hasAdvice pair) := by
  have stream := ExactlyPricedBy.append
    (ExactlyPricedBy.append (imageEvents_exactlyPricedBy full s hasImage same.image
      same.imageWords) fun _ =>
        adviceEvents_exactlyPricedBy full s hasAdvice same.advice same.adviceWords)
    fun _ => valueEvents_exactlyPricedBy full s pair same.valueTime
  have run := ExactlyPricedBy.append (readEvents_exactlyPricedBy full plan config same.ram
    same.time) fun _ => exactlyPricedBy_append_done stream
  unfold FullShape.memoryStreamRows FullShape.memoryValueRows
  unfold Binary.streamAfterSpec MemoryStream.streamSpec
  simp only [List.append_assoc] at run ⊢
  exact run

end Stream

end BinaryJoltQed.Piop.Composition.Full