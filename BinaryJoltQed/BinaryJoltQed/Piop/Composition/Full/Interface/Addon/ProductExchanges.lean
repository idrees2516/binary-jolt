import BinaryJoltQed.Piop.Composition.Full.Interface.AddonPricing
import BinaryJoltQed.Piop.Ledger.Defs.Full.Schedule

/-!
# Exact pricing of the binary product exchanges

The binary products (Xgf128 and Zbc) add two exchanges to the host. Each is a run of verifier
draws with no prover message.

* The registration, before the slot stage: per product, one gather phase of its record point and
  five gather coefficients. The closing product also draws the slot lane pair and the two slot
  multipliers in the same squeeze. The ledger charges those as a second part.
* The preparation, at the bytecode stage: per product, one record phase.

Exact pricing reads only the number of ledger nodes (`ExactlyPricedBy.of_length_eq`). So a run of
challenges, each with more than one value, is exactly priced by any rows with one node per
challenge (`exactlyPricedBy_challengesThen`). A phase of the epoch-1 ledger has one node per
nonempty part (`length_ledgerNodes_liftDraw`).

## Main definitions

* `challengesThen`: vector challenges of the given lengths in a row, then a protocol.
* `productRegistrationLengths`, `productRegistrationRows`: the registration draws and rows.
* `productPreparationLengths`, `productPreparationRows`: the preparation draws and rows.

## Main results

* `ExactlyPricedBy.of_length_eq`: exact pricing reads only the number of nodes.
* `exactlyPricedBy_challengesThen`: one node per challenge prices a run of challenges.
* `productRegistration_exactlyPricedBy`: the registration is exactly priced by its rows.
* `productPreparation_exactlyPricedBy`: the preparation is exactly priced by its rows.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor Interaction.TwoParty.Lens
open Verifier.Transcript (F128)
open Ledger (ChallengeGroup GroupKind group)
open Ledger.Epoch1 (coordinates)
open Ledger.Full (lift)

/-! ### Runs of challenges -/

/-- **Exact pricing reads only the number of nodes.** Two row lists with as many ledger nodes
price the same protocols exactly. A position check and a count read nothing else. -/
theorem ExactlyPricedBy.of_length_eq {e e' : List Ledger.Full.Event} {p : OracleProtocolSpec}
    (same : (ledgerNodes e).length = (ledgerNodes e').length) (h : ExactlyPricedBy e p) :
    ExactlyPricedBy e' p where
  priced := by
    intro n draw
    rw [← same]
    exact h.priced n draw
  exact path := by
    rw [← same]
    exact h.exact path

/-- **Vector challenges in a row, then a protocol.** The verifier draws one vector of field
elements per entry of `lengths`, in order, then runs `rest`. No prover message sits between
the draws. -/
def challengesThen : List ℕ → OracleProtocolSpec → OracleProtocolSpec
  | [], rest => rest
  | n :: lengths, rest => OracleProtocolSpec.challenge (Fin n → F128) (challengesThen lengths rest)

/-- Plain draws of the given lengths price the challenges of those lengths. This is the model row
list that the general statement compares against. -/
theorem exactlyPricedBy_plainRun (site : Ledger.Full.Site) {es : List Ledger.Full.Event}
    {rest : OracleProtocolSpec} (h : ExactlyPricedBy es rest) :
    ∀ lengths : List ℕ, ExactlyPricedBy
      (lengths.flatMap (Ledger.Full.plainLinear site) ++ es) (challengesThen lengths rest)
  | [] => h
  | n :: lengths => by
    have head := exactlyPricedBy_vectorDraw site (guard := .plain) (group (.linear n) 0) rfl
      (exactlyPricedBy_plainRun site h lengths)
    rw [coordinates_group] at head
    rw [List.flatMap_cons, List.append_assoc]
    exact head

/-- Plain draws of nonzero lengths have one node each. -/
theorem length_ledgerNodes_plainRun (site : Ledger.Full.Site) :
    ∀ lengths : List ℕ, (∀ n ∈ lengths, n ≠ 0) →
      (ledgerNodes (lengths.flatMap (Ledger.Full.plainLinear site))).length = lengths.length
  | [], _ => rfl
  | n :: lengths, pos => by
    have one := ledgerNodes_draw_length site (guard := .plain) (group (.linear n) 0) rfl
    rw [coordinates_group, show (GroupKind.linear n).len = n from rfl,
      ite_eq_right (pos n List.mem_cons_self)] at one
    have plain : Ledger.Full.plainLinear site n =
        Ledger.Full.draw site .plain (group (.linear n) 0) := rfl
    rw [List.flatMap_cons, ledgerNodes_append, List.length_append, plain, one,
      length_ledgerNodes_plainRun site lengths fun m mem => pos m (List.mem_cons_of_mem _ mem),
      List.length_cons, Nat.add_comm]

/-- **One node per challenge prices a run of challenges.** Each length is nonzero, so each
challenge has more than one value and takes one priced draw. Rows `e₁` with one node per
challenge, followed by rows that exactly price `rest`, then exactly price the whole run.

The premise `pos` is needed: an empty vector has one value and takes no node. -/
theorem exactlyPricedBy_challengesThen (lengths : List ℕ) (pos : ∀ n ∈ lengths, n ≠ 0)
    {e₁ es : List Ledger.Full.Event} {rest : OracleProtocolSpec}
    (count : (ledgerNodes e₁).length = lengths.length) (h : ExactlyPricedBy es rest) :
    ExactlyPricedBy (e₁ ++ es) (challengesThen lengths rest) := by
  refine (exactlyPricedBy_plainRun .bigintGathers h lengths).of_length_eq ?_
  rw [ledgerNodes_append, ledgerNodes_append, List.length_append, List.length_append, count,
    length_ledgerNodes_plainRun _ lengths pos]

/-! ### Phases of the epoch-1 ledger -/

/-- The coordinates of two group lists are those of each, added. -/
theorem coordinates_append (a b : List ChallengeGroup) :
    coordinates (a ++ b) = coordinates a + coordinates b := by
  simp [coordinates]

/-- **A phase of the epoch-1 ledger has one node per part.** Each part draws some coordinate
and the guard is priced. Then the lifted draw has as many ledger nodes as parts. -/
theorem length_ledgerNodes_liftDraw (site : Ledger.Epoch1.Site) {guard : Ledger.Epoch1.Guard}
    (priced : guard.priced = true) (parts : List (List ChallengeGroup))
    (pos : ∀ part ∈ parts, coordinates part ≠ 0) :
    (ledgerNodes (lift (Ledger.Epoch1.draw site guard parts))).length = parts.length := by
  rcases parts with _ | ⟨first, others⟩
  · simp [Ledger.Epoch1.draw, Ledger.Epoch1.fieldDraw, coordinates, ledgerNodes, lift]
  · have nonzero : coordinates (first :: others).flatten ≠ 0 := by
      have := pos first List.mem_cons_self
      rw [List.flatten_cons, coordinates_append]
      omega
    have kept : (first :: others).filter (fun part => !decide (coordinates part = 0)) =
        first :: others :=
      List.filter_eq_self.2 fun part mem => by simpa using pos part mem
    unfold Ledger.Epoch1.draw Ledger.Epoch1.fieldDraw
    rw [ite_eq_right nonzero]
    simp [ledgerNodes, lift, Ledger.Full.Event.nodes, Ledger.Epoch1.Event.nodes,
      Ledger.Epoch1.Squeeze.nodes, priced, kept]

/-! ### The registration before the slot stage -/

/-- **The parts of one product's gather phase.** The head is the record point of `recordBits`
coordinates. Without the close, one part: the point and five gather coefficients. The closing
product adds the slot lane pair to that part, then a second part of the two slot multipliers.
`crates/binary-jolt-verifier/src/grinding/phase.rs::PhaseGroups::binary_gather`,
`crates/binary-jolt-verifier/src/grinding/phase.rs::PhaseGroups::gather` -/
def productGatherParts (recordBits : ℕ) (closing : Bool) : List (List ChallengeGroup) :=
  Ledger.Epoch1.gatherParts (group (.point recordBits) 0) 5 closing

/-- Each part of a product's gather phase draws some coordinate. -/
theorem coordinates_productGatherParts (recordBits : ℕ) (closing : Bool) :
    ∀ part ∈ productGatherParts recordBits closing, coordinates part ≠ 0 := by
  cases closing <;>
    simp [productGatherParts, Ledger.Epoch1.gatherParts, coordinates_append, coordinates_group,
      GroupKind.len]

/-- **The ledger rows of the product registration.** Per product, its gather phase. The closing
product is the one that `final` names. -/
def productRegistrationRows (products : List (Ledger.Epoch1.Product × Ledger.Epoch1.ProductShape))
    (final : Option Ledger.Epoch1.Product) : List Ledger.Full.Event :=
  lift (products.flatMap fun (product, dims) =>
    Ledger.Epoch1.draw (.binaryGather product) (.phase 2)
      (productGatherParts dims.recordBits (final = some product)))

/-- **The draws of the product registration.** Per product, one vector per part of its gather
phase. Rust accounts the phase's groups together, but draws each coordinate with its own
scalar call: the point by `point_scalars`, then the coefficients by `gather_lambdas`. This model
groups the scalars of each part into one vector of uniform draws. The transcript layer must
still show that those scalar calls give the same values as one vector draw. The closing
product's second vector and the end of its first are the host's slot lane pair and slot
multipliers. Rust accounts them in this phase, and the slot stage draws them right after.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::register`,
`crates/binary-jolt-verifier/src/grinding/vector.rs::PhaseDraws::point_scalars`,
`crates/binary-jolt-verifier/src/grinding/vector.rs::PhaseDraws::gather_lambdas` -/
def productRegistrationLengths
    (products : List (Ledger.Epoch1.Product × Ledger.Epoch1.ProductShape))
    (final : Option Ledger.Epoch1.Product) : List ℕ :=
  products.flatMap fun (product, dims) =>
    (productGatherParts dims.recordBits (final = some product)).map coordinates

/-- **The product registration is exactly priced by its rows.** Each product's gather phase has
one node per part. Each part draws some coordinate, so each vector takes one priced draw.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::register` -/
theorem productRegistration_exactlyPricedBy
    (products : List (Ledger.Epoch1.Product × Ledger.Epoch1.ProductShape))
    (final : Option Ledger.Epoch1.Product) :
    ExactlyPricedBy (productRegistrationRows products final)
      (challengesThen (productRegistrationLengths products final) OracleProtocolSpec.done) := by
  have rows := exactlyPricedBy_challengesThen (productRegistrationLengths products final)
    (e₁ := productRegistrationRows products final) ?pos ?count exactlyPricedBy_done
  · rwa [List.append_nil] at rows
  case pos =>
    simp only [productRegistrationLengths, List.mem_flatMap, List.mem_map]
    rintro n ⟨⟨product, dims⟩, -, part, mem, rfl⟩
    exact coordinates_productGatherParts _ _ part mem
  case count =>
    induction products with
    | nil => rfl
    | cons head tail ih =>
      obtain ⟨product, dims⟩ := head
      simp only [productRegistrationRows, productRegistrationLengths, List.flatMap_cons,
        Ledger.Full.lift_append, ledgerNodes_append, List.length_append, List.length_map] at ih ⊢
      have one := length_ledgerNodes_liftDraw (.binaryGather product) (guard := .phase 2) rfl _
        (coordinates_productGatherParts dims.recordBits (final = some product))
      omega

/-! ### The preparation at the bytecode stage -/

/-- **The ledger rows of the product preparation.** Per product, its record phase.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
def productPreparationRows (products : List (Ledger.Epoch1.Product × Ledger.Epoch1.ProductShape)) :
    List Ledger.Full.Event :=
  lift (products.flatMap fun (product, dims) =>
    Ledger.Epoch1.draw (.binaryRecords product) (.phase 1) [dims.storedRecordGroups product])

/-- **The draws of the product preparation.** Per product, one vector: its source and count
coefficients, its record point, then its mirror coefficients.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare` -/
def productPreparationLengths
    (products : List (Ledger.Epoch1.Product × Ledger.Epoch1.ProductShape)) : List ℕ :=
  products.map fun (product, dims) => coordinates (dims.storedRecordGroups product)

/-- Each product's record phase draws some coordinate: its record coefficients. -/
theorem coordinates_storedRecordGroups_ne_zero (product : Ledger.Epoch1.Product)
    (dims : Ledger.Epoch1.ProductShape) : coordinates (dims.storedRecordGroups product) ≠ 0 := by
  cases product <;>
    simp [Ledger.Epoch1.ProductShape.storedRecordGroups, coordinates_append, coordinates_group,
      GroupKind.len, Ledger.Epoch1.Product.recordCoefficients]

/-- **The product preparation is exactly priced by its rows.** Each product's record phase is
one node, and its vector has some coordinate.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare` -/
theorem productPreparation_exactlyPricedBy
    (products : List (Ledger.Epoch1.Product × Ledger.Epoch1.ProductShape)) :
    ExactlyPricedBy (productPreparationRows products)
      (challengesThen (productPreparationLengths products) OracleProtocolSpec.done) := by
  have rows := exactlyPricedBy_challengesThen (productPreparationLengths products)
    (e₁ := productPreparationRows products) ?pos ?count exactlyPricedBy_done
  · rwa [List.append_nil] at rows
  case pos =>
    simp only [productPreparationLengths, List.mem_map]
    rintro n ⟨⟨product, dims⟩, -, rfl⟩
    exact coordinates_storedRecordGroups_ne_zero product dims
  case count =>
    induction products with
    | nil => rfl
    | cons head tail ih =>
      obtain ⟨product, dims⟩ := head
      simp only [productPreparationRows, productPreparationLengths, List.flatMap_cons,
        Ledger.Full.lift_append, ledgerNodes_append, List.length_append, List.length_map,
        List.map_cons, List.length_cons] at ih ⊢
      have one := length_ledgerNodes_liftDraw (.binaryRecords product) (guard := .phase 1) rfl
        [dims.storedRecordGroups product] fun part mem => by
          rw [List.mem_singleton.1 mem]
          exact coordinates_storedRecordGroups_ne_zero product dims
      rw [List.length_singleton] at one
      omega

end BinaryJoltQed.Piop.Composition.Full
