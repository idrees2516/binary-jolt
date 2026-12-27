import BinaryJoltQed.Piop.Keccak.Chains.Proofs.TickPrice
import BinaryJoltQed.Piop.Ledger.Defs.Full.Events
import BinaryJoltQed.Piop.Ledger.Defs.Full.Schedule

/-!
# The Keccak chain's price against the ledger's tick events

The chain proofs bound the error of the BitZ forest and the Keccak GKR run as one chain of ticks.
The ledger prices the same ticks as rows of events. This file shows that the chain's bound is at
most the ledger's price, tick by tick and in total.

A shared tick's charges sit in these ledger rows:
* the Keccak product point and the two batch coefficients: the product row, at loss 47 over the
  $2^{128} - 2^{64}$ points outside $\mathbb{F}_{2^{64}}$;
* batched round `j`: round `j` of the tick's window (`tickRoundId`), at its degree in
  `sharedDegrees`;
* the BitZ layer's opening and closing: the draw of its child point (`tickPartnerEvents`);
* the Keccak closing `β`: the `β` row, at loss 2.

## Main statements

* `productRow_error_le`: $46/(2^{128}-2^{64}) + 1/2^{128} \le 47/(2^{128}-2^{64})$.
* `tickEvents_nodes`: the ledger nodes of a shared tick, in order.
* `tickError_le_tickEvents`: one shared tick of the chain against the ledger's tick events.
* `tickSchedule_error_le`: all ticks of the chain against the ledger's tick schedule.

The degrees are `Tick::shared_degrees` at
`crates/binary-jolt-verifier/src/chains.rs::Tick::shared_degrees`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Ledger.Full

open scoped ENNReal
open BinaryJoltQed.Verifier.Transcript
open BinaryJoltQed.Piop.Keccak (pairedTickRoundsBound sharedRoundsTotal sharedRoundDegree
  keccakLayerBound productPointCount)

/-! ### The ledger's total over a list of events -/

/-- **The ledger's error of a list of events**: the sum of the errors of their nodes. -/
def eventsError (events : List Event) : ℝ≥0∞ :=
  ((events.flatMap Event.nodes).map (·.charge.error)).sum

/-- The error of two lists of events in a row is the sum of their errors. -/
theorem eventsError_append (first second : List Event) :
    eventsError (first ++ second) = eventsError first + eventsError second := by
  simp [eventsError, List.flatMap_append]

/-- The error of the events of `n` steps in a row is the sum of the steps' errors. -/
theorem eventsError_flatMap_range (f : ℕ → List Event) :
    ∀ n, eventsError ((List.range n).flatMap f) = ∑ i ∈ Finset.range n, eventsError (f i)
  | 0 => by simp [eventsError]
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, eventsError_append,
      eventsError_flatMap_range f n, Finset.sum_range_succ]
    simp

/-- **A block of the full schedule is charged at most the full ledger's error.** The full
ledger's error is the charge of the whole schedule, and charges add over concatenation. -/
theorem eventsError_le_ledgerError_of_infix (full : FullShape) {events : List Event}
    (isInfix : events <:+: full.schedule) : eventsError events ≤ full.ledgerError := by
  obtain ⟨before, after, split⟩ := isInfix
  change eventsError events ≤ eventsError full.schedule
  rw [← split, eventsError_append, eventsError_append]
  exact le_add_right le_add_self

/-- The field size is $2^{128}$. -/
theorem fieldSize_eq_natCast : fieldSize = ((2 ^ 128 : ℕ) : ℝ≥0∞) := by
  have card : Fintype.card F128 = 2 ^ 128 := field_card_eq_two_pow_128
  change (Fintype.card F128 : ℝ≥0∞) = _
  rw [card]

/-- The product point's challenge set has $2^{128} - 2^{64}$ elements, the ledger's denominator. -/
theorem productPointCount_eq : ((productPointCount : ℕ) : ℝ≥0∞) = fieldSize - 2 ^ 64 := by
  show ((2 ^ 128 - 2 ^ 64 : ℕ) : ℝ≥0∞) = _
  rw [ENNReal.natCast_sub, fieldSize_eq_natCast]
  norm_num

/-- A list of degrees, each over the field size, sums to their sum over the field size. -/
theorem sum_map_div_fieldSize :
    ∀ degrees : List ℕ, (degrees.map fun d : ℕ => (d : ℝ≥0∞) / fieldSize).sum =
      (degrees.sum : ℝ≥0∞) / fieldSize
  | [] => by simp
  | d :: degrees => by
    rw [List.map_cons, List.sum_cons, List.sum_cons, sum_map_div_fieldSize degrees, Nat.cast_add,
      ENNReal.add_div]

/-- A window's events have the window's nodes, also when the window has no round. -/
theorem sumcheck_nodes (stage : Stage) (degrees : List ℕ) :
    (sumcheck ⟨stage, degrees⟩).flatMap Event.nodes = Window.nodes ⟨stage, degrees⟩ := by
  unfold sumcheck
  split_ifs with h
  · simp at h
    simp [Window.nodes, h]
  · simp [Event.nodes]

/-- **A window of rounds costs the sum of its degrees over the field size.** Each round is one
ledger node priced at its degree. The premise `hloss` says no round carries a selector loss
(`Window.selectorLoss`): it holds for every window but the Keccak slot windows. -/
theorem eventsError_sumcheck (stage : Stage) (degrees : List ℕ)
    (hloss : ∀ index, Window.selectorLoss ⟨stage, degrees⟩ index = 0) :
    eventsError (sumcheck ⟨stage, degrees⟩) = (degrees.sum : ℝ≥0∞) / fieldSize := by
  rw [eventsError, sumcheck_nodes, ← sum_map_div_fieldSize, Window.nodes, List.map_map]
  conv_rhs => rw [← List.zipIdx_map_fst 0 degrees, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun ⟨degree, index⟩ _ => ?_)
  change Charge.error (.base (.binary (degree + Window.selectorLoss ⟨stage, degrees⟩ index))) =
    ((degree : ℕ) : ℝ≥0∞) / fieldSize
  rw [hloss index, add_zero]
  rfl

/-! ### Rust's degrees of a shared tick in the ledger -/

/-- The sum of a function over `List.range n` is its sum over `Finset.range n`. -/
theorem list_sum_map_range (f : ℕ → ℕ) :
    ∀ n, ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, list_sum_map_range f n,
      Finset.sum_range_succ]
    simp

/-- **The ledger's shared degrees are the chain's, with partner degree `5`.** Both give round
`j` the degree `5` while the BitZ layer runs and `3` after it. Rust's `ARITY + 1` is `5`.
`crates/binary-jolt-verifier/src/chains.rs::Tick::shared_degrees` -/
theorem sum_sharedDegrees (bitzRounds keccakRounds : ℕ) :
    (sharedDegrees bitzRounds keccakRounds).sum = sharedRoundsTotal bitzRounds keccakRounds 5 :=
  list_sum_map_range (sharedRoundDegree bitzRounds 5) _

/-- A larger partner degree gives a larger total. -/
theorem sharedRoundsTotal_mono (R K : ℕ) {d e : ℕ} (h : d ≤ e) :
    sharedRoundsTotal R K d ≤ sharedRoundsTotal R K e := by
  refine Finset.sum_le_sum fun round _ => ?_
  unfold sharedRoundDegree
  split_ifs <;> omega

/-! ### The product row -/

/-- **The product row covers the product point and the coefficients.** The product point costs
`46 / (2 ^ 128 - 2 ^ 64)` and the two coefficients `1 / 2 ^ 128`. Their sum is at most the
ledger's charge on a shared tick's product row, `47 / (2 ^ 128 - 2 ^ 64)`.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::Tick::verify` (`alpha_b`, `alpha_k`) -/
theorem productRow_error_le :
    ((46 : ℕ) : ℝ≥0∞) / (productPointCount : ℝ≥0∞) + ((1 : ℕ) : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) ≤
      (Charge.subfieldFree 47).error := by
  show _ ≤ ((47 : ℕ) : ℝ≥0∞) / (fieldSize - 2 ^ 64)
  rw [← productPointCount_eq]
  calc _ ≤ ((46 : ℕ) : ℝ≥0∞) / (productPointCount : ℝ≥0∞) +
        ((1 : ℕ) : ℝ≥0∞) / (productPointCount : ℝ≥0∞) :=
      add_le_add le_rfl (ENNReal.div_le_div_left (Nat.cast_le.mpr (Nat.sub_le _ _)) _)
    _ = _ := by rw [ENNReal.div_add_div_same, ← Nat.cast_add]

/-- The product row of a shared tick costs `47 / (2 ^ 128 - 2 ^ 64)`. -/
theorem eventsError_sharedProduct (layer : ℕ) :
    eventsError (keccakProductEvents layer true) = (Charge.subfieldFree 47).error := by
  simp [eventsError, keccakProductEvents, Event.nodes, Row.nodes, Row.charge]

/-- The product row of a layer alone costs `46 / (2 ^ 128 - 2 ^ 64)`. -/
theorem eventsError_loneProduct (layer : ℕ) :
    eventsError (keccakProductEvents layer false) =
      ((46 : ℕ) : ℝ≥0∞) / (productPointCount : ℝ≥0∞) := by
  rw [productPointCount_eq]
  simp [eventsError, keccakProductEvents, Event.nodes, Row.nodes, Row.charge, Charge.error]

/-- The `β` row costs `2 / 2 ^ 128`. -/
theorem eventsError_beta (layer : ℕ) :
    eventsError (keccakBetaEvents layer) = ((2 : ℕ) : ℝ≥0∞) / fieldSize := by
  simp [eventsError, keccakBetaEvents, Event.nodes, Row.nodes, Row.charge, Charge.error,
    Price.error, Price.idealError, nodeError]

/-- The absorbs and the check of a shared tick cost nothing. -/
theorem eventsError_tickChecks (bitz layer : ℕ) :
    eventsError ([.base (.absorb (.exponentChildren bitz)), .absorb (.keccakTerminals layer),
      .check (.tickProduct bitz)] : List Event) = 0 := by
  simp [eventsError, Event.nodes, Epoch1.Event.nodes]

/-- The absorb and the check of a lone Keccak layer cost nothing. -/
theorem eventsError_layerChecks (layer : ℕ) :
    eventsError ([.absorb (.keccakTerminals layer), .check (.keccakLayer layer)] : List Event) =
      0 := by
  simp [eventsError, Event.nodes]

/-! ### One shared tick -/

/-- **The ledger events that price the BitZ layer of a shared tick**: the draw of its child
point. The chain's opening and closing of the BitZ layer are charged here.
`crates/binary-jolt-verifier/src/bitz/exponent/gkr.rs::Tick::verify` -/
def tickPartnerEvents (bitz : ℕ) : List Event :=
  lift (Epoch1.draw (.exponentChild bitz) (.phase 1) [group (.point 2) 0])

/-- **The ledger node of batched round `round` of the tick of BitZ layer `bitz`.** The chain's
round `round` of that tick is charged here. -/
def tickRoundId (bitz round : ℕ) : NodeId := .round (.tick bitz) round

/-- A shared tick's events: the product row, the shared rounds, the absorbs and the check, the
BitZ child draw, then `β`. -/
theorem tickEvents_shared {bits : ℕ} (schedule : Integer.ExponentSchedule bits)
    (keccak : KeccakShape) (bitz layer : ℕ) :
    tickEvents schedule keccak (some bitz) (some layer) =
      keccakProductEvents layer true ++
        sumcheck ⟨.tick bitz, sharedDegrees (schedule.parentVars bitz) keccak.layerRounds⟩ ++
        ([.base (.absorb (.exponentChildren bitz)), .absorb (.keccakTerminals layer),
          .check (.tickProduct bitz)] : List Event) ++
        tickPartnerEvents bitz ++ keccakBetaEvents layer :=
  rfl

/-- **The ledger nodes of a shared tick, in order.** The product row; round `j` at
`tickRoundId bitz j` with its degree from `sharedDegrees`; the BitZ child draw; and `β`. This
is the map from the chain's charges to ledger rows. -/
theorem tickEvents_nodes {bits : ℕ} (schedule : Integer.ExponentSchedule bits)
    (keccak : KeccakShape) (bitz layer : ℕ) :
    (tickEvents schedule keccak (some bitz) (some layer)).flatMap Event.nodes =
      (⟨.draw (.keccakProduct layer), .subfieldFree 47⟩ : Node) ::
        ((sharedDegrees (schedule.parentVars bitz) keccak.layerRounds).zipIdx.map
          fun (degree, round) => (⟨tickRoundId bitz round, .base (.binary degree)⟩ : Node)) ++
        (tickPartnerEvents bitz).flatMap Event.nodes ++
        [(⟨.draw (.keccakBeta layer), .base (.binary 2)⟩ : Node)] := by
  rw [tickEvents_shared]
  simp only [List.flatMap_append, sumcheck_nodes]
  simp [keccakProductEvents, keccakBetaEvents, Event.nodes, Epoch1.Event.nodes, Row.nodes,
    Row.charge, Window.nodes, Window.selectorLoss, tickRoundId]

/-- **One shared tick of the chain against the ledger's tick events.** The chain's round-by-round
bound for the tick of BitZ layer `bitz` and Keccak layer `layer` is at most the ledger's error of
that tick. Premises:
* the BitZ layer's degrees are at most `D ≤ 5`, Rust's `ARITY + 1`;
* the BitZ layer's opening and closing cost at most its child draw in the ledger.

The product point and coefficients fit the product row (`productRow_error_le`). Round `j` fits
ledger round `j`, since its degree is at most that of `sharedDegrees`. `β` fits the `β` row.
`crates/binary-jolt-verifier/src/chains.rs::Tick::shared_degrees` -/
theorem tickError_le_tickEvents {bits : ℕ} (schedule : Integer.ExponentSchedule bits)
    (keccak : KeccakShape) (bitz layer : ℕ) {opening closing : ℝ≥0∞} {D : ℕ} (hD : D ≤ 5)
    (hpartner : opening + closing ≤ eventsError (tickPartnerEvents bitz)) :
    pairedTickRoundsBound keccak.layerRounds opening closing (schedule.parentVars bitz) D ≤
      eventsError (tickEvents schedule keccak (some bitz) (some layer)) := by
  have hS := sharedRoundsTotal_mono (schedule.parentVars bitz) keccak.layerRounds
    (max_le hD (by norm_num) : max D 3 ≤ 5)
  rw [tickEvents_shared]
  simp only [eventsError_append]
  rw [eventsError_sharedProduct, eventsError_sumcheck (.tick bitz) _ fun _ => rfl,
    sum_sharedDegrees, eventsError_tickChecks,
    eventsError_beta, fieldSize_eq_natCast, add_zero]
  calc pairedTickRoundsBound keccak.layerRounds opening closing (schedule.parentVars bitz) D
      = (((46 : ℕ) : ℝ≥0∞) / (productPointCount : ℝ≥0∞) +
        ((1 : ℕ) : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞)) +
        ((sharedRoundsTotal (schedule.parentVars bitz) keccak.layerRounds (max D 3) : ℕ) :
          ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) +
        ((2 : ℕ) : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) + (opening + closing) := by
        rw [pairedTickRoundsBound]
        simp only [div_eq_mul_inv]
        push_cast
        ring
    _ ≤ (Charge.subfieldFree 47).error +
        ((sharedRoundsTotal (schedule.parentVars bitz) keccak.layerRounds 5 : ℕ) : ℝ≥0∞) /
          ((2 ^ 128 : ℕ) : ℝ≥0∞) +
        ((2 : ℕ) : ℝ≥0∞) / ((2 ^ 128 : ℕ) : ℝ≥0∞) + eventsError (tickPartnerEvents bitz) :=
      add_le_add (add_le_add (add_le_add productRow_error_le
        (ENNReal.div_le_div_right (Nat.cast_le.mpr hS) _)) le_rfl) hpartner
    _ = _ := add_right_comm _ _ _

/-- **A Keccak layer alone against the ledger.** With the ledger's rounds per layer, the chain's
bound for a lone Keccak layer equals the ledger's error of its events.
`crates/binary-jolt-keccak-gkr/src/verify.rs::layer_term` -/
theorem keccakLayerBound_le_layerEvents (shape : BinaryJoltQed.Piop.Keccak.Shape)
    (keccak : KeccakShape) (hrounds : shape.layerRounds = keccak.layerRounds) (layer : ℕ) :
    keccakLayerBound shape ≤ eventsError (keccak.layerEvents layer) := by
  rw [KeccakShape.layerEvents]
  simp only [eventsError_append]
  rw [eventsError_loneProduct, eventsError_sumcheck (.keccakLayer layer) _ fun _ => rfl,
    eventsError_layerChecks, eventsError_beta,
    fieldSize_eq_natCast, keccakLayerBound, hrounds, List.sum_replicate, smul_eq_mul]
  refine le_of_eq ?_
  simp only [div_eq_mul_inv]
  push_cast
  ring

/-- **The rounds per layer agree.** The chain's Keccak shape with depth 12 and instance
exponent `n` has the ledger's `n + 8` rounds per layer: `n - 4` pack rounds, one segment round
and 11 position rounds.
`crates/binary-jolt-keccak-gkr/src/shape.rs::Shape::layer_rounds` -/
theorem layerRounds_eq (shape : BinaryJoltQed.Piop.Keccak.Shape) (keccak : KeccakShape)
    (hdepth : shape.depth = 12) (hlog : shape.nLog = keccak.instanceLog) :
    shape.layerRounds = keccak.layerRounds := by
  have hclog : Nat.clog 2 2 = 1 := by simpa using Nat.clog_pow 2 1 (by norm_num)
  have hpack := shape.pack_le
  simp only [BinaryJoltQed.Piop.Keccak.Shape.layerRounds, BinaryJoltQed.Piop.Keccak.Shape.yVars,
    BinaryJoltQed.Piop.Keccak.Shape.packVars, BinaryJoltQed.Piop.Keccak.Shape.segLog,
    BinaryJoltQed.Piop.Keccak.Shape.segments, BinaryJoltQed.Piop.Keccak.localVars,
    KeccakShape.layerRounds, hdepth, hclog]
  omega

/-! ### All ticks -/

/-- **The chain's bound for one tick of the ledger's schedule.** The tick pairs BitZ layer
`bitz` and Keccak layer `layer`, either possibly absent:
* both present: the round-by-round shared tick, `pairedTickRoundsBound`;
* only BitZ: the lone BitZ layer's bound `alone bitz`;
* only Keccak: the lone Keccak layer's bound `keccakLayerBound`.

The BitZ costs are parameters: `opening bitz` and `closing bitz` in a shared tick, and
`D` bounds the BitZ degrees. -/
def chainTickBound {bits : ℕ} (schedule : Integer.ExponentSchedule bits) (keccak : KeccakShape)
    (shape : BinaryJoltQed.Piop.Keccak.Shape) (alone opening closing : ℕ → ℝ≥0∞) (D : ℕ) :
    Option ℕ → Option ℕ → ℝ≥0∞
  | some bitz, some _ =>
    pairedTickRoundsBound keccak.layerRounds (opening bitz) (closing bitz)
      (schedule.parentVars bitz) D
  | some bitz, none => alone bitz
  | none, some _ => keccakLayerBound shape
  | none, none => 0

/-- **All ticks of the chain against the ledger's tick schedule.** Sum the chain's bound over the
ticks, aligned at the end as the ledger aligns them. The sum is at most the ledger's error of its
whole tick schedule. Premises:
* the chain's and the ledger's Keccak layers have the same rounds;
* the BitZ degrees are at most `D ≤ 5`, Rust's `ARITY + 1`;
* each lone BitZ layer costs at most the ledger's lone layer;
* each BitZ layer's opening and closing in a shared tick cost at most its child draw.
`crates/binary-jolt-verifier/src/chains.rs::Chains::ticks` -/
theorem tickSchedule_error_le {bits : ℕ} (schedule : Integer.ExponentSchedule bits)
    (keccak : KeccakShape) (shape : BinaryJoltQed.Piop.Keccak.Shape)
    (hrounds : shape.layerRounds = keccak.layerRounds) (alone opening closing : ℕ → ℝ≥0∞)
    {D : ℕ} (hD : D ≤ 5) (halone : ∀ bitz, alone bitz ≤ eventsError (loneLayerEvents schedule bitz))
    (hpartner : ∀ bitz, opening bitz + closing bitz ≤ eventsError (tickPartnerEvents bitz)) :
    ∑ index ∈ Finset.range (max schedule.layerCount keccakDepth),
        chainTickBound schedule keccak shape alone opening closing D
          (alignedLayer (max schedule.layerCount keccakDepth) schedule.layerCount index)
          (alignedLayer (max schedule.layerCount keccakDepth) keccakDepth index) ≤
      eventsError (tickSchedule schedule keccak) := by
  simp only [tickSchedule]
  rw [eventsError_flatMap_range]
  refine Finset.sum_le_sum fun index _ => ?_
  generalize alignedLayer (max schedule.layerCount keccakDepth) schedule.layerCount index = first
  generalize alignedLayer (max schedule.layerCount keccakDepth) keccakDepth index = second
  rcases first with _ | bitz <;> rcases second with _ | layer
  · exact zero_le
  · exact keccakLayerBound_le_layerEvents shape keccak hrounds layer
  · exact halone bitz
  · exact tickError_le_tickEvents schedule keccak bitz layer hD (hpartner bitz)

end BinaryJoltQed.Piop.Ledger.Full
