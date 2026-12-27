import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.ProductExchanges
import BinaryJoltQed.Piop.Composition.Full.Interface.Proof
import BinaryJoltQed.Piop.Composition.Full.Spine.CarrylessSlots

/-!
# The ledger prices of the carry-less product

The `prices` field of the carry-less product's proof (`CarrylessParts.proof`) asks that the
ledger prices the product's exchanges exactly, and that an exchange that does not run has no
rows (`AddonPricesMatch`). This file proves that field from the rows that the slots take as
parameters: `gatherEvents` before `router.slots` and `recordEvents` before `memory.bytecode`.

Rust registers the carry-less product in one phase `BinaryGather` that draws the record point
$\sigma$ and the five gather coefficients $\lambda$
(`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs:58`), and prepares it in one phase
`BinaryRecords` (`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs:140`). It does both
only for a product endpoint in the proof, so only where the carry-less family has records
(`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`, `:210-217`), and it
reads the product's cycles only for a registered product
(`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles`, `:751`). The slots
run exactly there (`CarrylessParts.runs`). The ledger rows of these phases are
`productRegistrationRows` and `productPreparationRows` for the product `cl`.

Exact pricing reads only the number of ledger nodes. The gather phase has one node, or two when
the carry-less gather closes the slot inputs (`Ledger.Epoch1.ReplayShape.finalProduct`). The
registration draws one vector, or two when it closes (`gatherSpec`), each with some coordinate.
So the rows price it at every shape.

## Main definitions

* `CarrylessParts.LedgerRowsAt`: the slots' rows are the carry-less product's ledger rows.

## Main results

* `registration_exactlyPricedBy`: a product's gather rows price its registration.
* `CarrylessParts.pricesMatch_of_not_runs`: where the slots do not run, the field holds.
* `CarrylessParts.pricesMatch_of_rows`: with the ledger rows where the slots run, it holds.
* `CarrylessParts.prices_of_rows`: the `prices` field of `CarrylessParts.proof`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine

open Interactive Interaction PFunctor
open Spec.Full.Epoch1 (Shape)
open Schedule (Addon familyOccupied)
open Verifier.Transcript (F128)
open Ledger.Epoch1 (Product ProductShape)

/-! ### The rows of the two phases -/

/-- The registration draws one vector, or two when its gather closes the slot inputs. -/
theorem gatherSpec_eq (logRecords : ℕ) (closing : Bool) :
    gatherSpec logRecords closing = challengesThen
      (if closing then [logRecords + 5 + 2, 2] else [logRecords + 5]) OracleProtocolSpec.done := by
  cases closing <;> rfl

/-- The record preparation draws one vector. -/
theorem recordSpec_eq (drawCount : ℕ) :
    recordSpec drawCount = challengesThen [drawCount] OracleProtocolSpec.done :=
  rfl

/-- **A product's gather phase has two nodes when it closes the slot inputs, one otherwise.**
The closing gather draws the slot multipliers as a second part.
`crates/binary-jolt-verifier/src/grinding/phase.rs::PhaseGroups::binary_gather` -/
theorem length_ledgerNodes_registration (product : Product) (dims : ProductShape)
    (final : Option Product) :
    (ledgerNodes (productRegistrationRows [(product, dims)] final)).length =
      if final = some product then 2 else 1 := by
  have nodes := length_ledgerNodes_liftDraw (.binaryGather product) (guard := .phase 2) rfl _
    (coordinates_productGatherParts dims.recordBits (final = some product))
  simp only [productRegistrationRows, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [nodes]
  by_cases closing : final = some product <;>
    simp [productGatherParts, Ledger.Epoch1.gatherParts, closing]

/-- **The carry-less record phase has one node.** -/
theorem length_ledgerNodes_preparation (dims : ProductShape) :
    (ledgerNodes (productPreparationRows [(.cl, dims)])).length = 1 := by
  have nodes := length_ledgerNodes_liftDraw (.binaryRecords .cl) (guard := .phase 1) rfl
    [dims.storedRecordGroups .cl] fun part mem => by
      rw [List.mem_singleton.1 mem]
      exact coordinates_storedRecordGroups_ne_zero .cl dims
  simp only [productPreparationRows, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [nodes, List.length_singleton]

/-- **Rows with as many nodes as the registration's draws price it.** Each draw has some
coordinate, so each takes one node. -/
theorem gather_exactlyPricedBy {logRecords : ℕ} {closing : Bool} {e : List Ledger.Full.Event}
    (count : (ledgerNodes e).length = if closing then 2 else 1) :
    ExactlyPricedBy e (gatherSpec logRecords closing) := by
  rw [gatherSpec_eq]
  have run := exactlyPricedBy_challengesThen
    (if closing then [logRecords + 5 + 2, 2] else [logRecords + 5])
    (fun n mem => by cases closing <;> simp at mem <;> omega) (e₁ := e)
    (by rw [count]; cases closing <;> rfl) exactlyPricedBy_done
  rwa [List.append_nil] at run

/-- **A product's gather rows price its registration**, whether or not its gather closes the
slot inputs. -/
theorem registration_exactlyPricedBy (logRecords : ℕ) (product : Product) (dims : ProductShape)
    (final : Option Product) :
    ExactlyPricedBy (productRegistrationRows [(product, dims)] final)
      (gatherSpec logRecords (decide (final = some product))) := by
  refine gather_exactlyPricedBy ?_
  rw [length_ledgerNodes_registration]
  by_cases closing : final = some product <;> simp [closing]

/-! ### Where the carry-less exchanges run -/

/-- The carry-less product has no exchange in a host stage. -/
theorem zbc_hostedAt (p : ExchangePosition) : Addon.zbc.hostedAt p = false := by
  cases p <;> rfl

/-- **The carry-less exchange after `spartan.outer` runs where Zbc is on and the carry-less
family has records.** Before `spartan.outer` it has no exchange.
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::rounds` -/
theorem zbc_runsAt {s : Shape} {p : ExchangePosition} (hp : p ≠ .beforeOuter) :
    Addon.zbc.runsAt s.derivedFacts s p =
      (Addon.zbc.enabled s.configuration && familyOccupied s .carrylessMultiply) := by
  cases p
  · exact absurd rfl hp
  all_goals
    simp only [Schedule.Addon.runsAt, Schedule.Addon.callStage?, Schedule.Addon.stagesAt,
      Schedule.Addon.partCondition, List.find?_cons, List.find?_nil, Schedule.Condition.holds]
    cases familyOccupied s .carrylessMultiply <;> rfl

namespace CarrylessParts

variable {H : Host} (C : CarrylessParts H.toHostObjects)
  (replay : ∀ s, Addon.zbc.enabled s.configuration = true → ∀ i d, H.CoreIdentities s i d →
    (C.view s).Relation (C.digits s) d →
      AddonStepValid H.sup .zbc (H.semantic s i d) (H.decodeRun s i d))

/-- Where the slots run, their rows are the rows of `contents`. -/
theorem slots_events_of_runs {s : Shape} (on : runs s = true) (p : ExchangePosition) :
    (C.slots replay).contents.events s p = C.contents.events s p := by
  simp only [slots, gatedContents, on, ↓reduceIte]

/-- Where the slots run, their protocols are the protocols of `contents`. -/
theorem slots_spec_of_runs {s : Shape} (on : runs s = true) (p : ExchangePosition) :
    (C.slots replay).contents.spec s p = C.contents.spec s p := by
  simp only [slots, gatedContents]
  rw [on]
  rfl

/-- **Where the slots do not run, the ledger prices them.** Zbc is off or the carry-less family
has no records; the slots have no row and every exchange is empty. -/
theorem pricesMatch_of_not_runs {s : Shape} (off : runs s = false) :
    AddonPricesMatch H .zbc (C.slots replay).contents s := by
  have empty : EmptySlots (C.slots replay).contents s :=
    gatedContents_empty runs C.contents s off
  intro p
  refine ⟨⟨fun _ => ?_, fun hosted => absurd hosted (by rw [zbc_hostedAt]; decide)⟩,
    fun _ _ => empty.events p⟩
  rw [empty.events p, empty.spec p]
  exact exactlyPricedBy_done

/-- **The slots' rows are the carry-less product's ledger rows** at the shape `s`. The carry-less
family has records, with the ledger dimensions `dims`. Before `router.slots` the rows are its
gather phase, which closes the slot inputs when the shape's ledger says so. Before
`memory.bytecode` they are its record phase.

This is unproved: `gatherEvents` and `recordEvents` are parameters of `CarrylessParts`, and no
module builds them from the shape's ledger yet.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::register`,
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare` -/
def LedgerRowsAt (s : Shape) : Prop :=
  ∃ dims, s.product .carrylessMultiply = some dims ∧
    C.gatherEvents s = productRegistrationRows [(.cl, dims)] s.ledgerBase.finalProduct ∧
    C.recordEvents s = productPreparationRows [(.cl, dims)]

/-- The carry-less family has records where the shape has its ledger dimensions. -/
theorem occupied_of_product {s : Shape} {dims : ProductShape}
    (h : s.product .carrylessMultiply = some dims) :
    familyOccupied s .carrylessMultiply = true := by
  unfold Spec.Full.Epoch1.Shape.product at h
  split at h
  · assumption
  · cases h

/-- The record vector has a coordinate: the count coefficient $\beta$. -/
theorem recordDrawCount_ne_zero (s : Shape) :
    (C.view s).recordDrawCount (C.digits s) false ≠ 0 := by
  simp only [Binary.BinaryView.recordDrawCount]
  omega

/-- **The ledger prices the carry-less slots** at every shape where the slots' rows are the
product's ledger rows wherever the slots run. Where the slots do not run, they are empty. Where
they run, each exchange runs and is priced by its rows: the gather by its phase, whether or not
it closes the slot inputs (`registration_exactlyPricedBy`), the reads by their rows
(`productReads_exactlyPricedBy`), and the record preparation by its one node.
`crates/binary-jolt-verifier/src/grinding/phase.rs::PhaseGroups::binary_gather` -/
theorem pricesMatch_of_rows {s : Shape} (rows : runs s = true → C.LedgerRowsAt s) :
    AddonPricesMatch H .zbc (C.slots replay).contents s := by
  cases on : runs s
  · exact C.pricesMatch_of_not_runs replay on
  obtain ⟨dims, _, gather, records⟩ := rows on
  intro p
  have active : p ≠ .beforeOuter → Addon.zbc.runsAt s.derivedFacts s p = true := fun hp => by
    rw [zbc_runsAt hp]
    exact on
  refine ⟨⟨fun _ => ?_, fun hosted => absurd hosted (by rw [zbc_hostedAt]; decide)⟩,
    fun _ idle => ?_⟩
  · rw [slots_events_of_runs C replay on, slots_spec_of_runs C replay on]
    cases p
    · exact exactlyPricedBy_done
    · change ExactlyPricedBy (C.gatherEvents s)
        (gatherSpec (C.view s).logRecords (gatherCloses s .cl))
      rw [gather]
      exact registration_exactlyPricedBy _ .cl dims _
    · exact productReads_exactlyPricedBy .cl (C.reads s)
    · change ExactlyPricedBy (C.recordEvents s)
        (recordSpec ((C.view s).recordDrawCount (C.digits s) false))
      rw [records, recordSpec_eq]
      have run := exactlyPricedBy_challengesThen
        [(C.view s).recordDrawCount (C.digits s) false]
        (fun n mem => List.mem_singleton.1 mem ▸ C.recordDrawCount_ne_zero s)
        (e₁ := productPreparationRows [(.cl, dims)])
        (by rw [length_ledgerNodes_preparation]; rfl) exactlyPricedBy_done
      rwa [List.append_nil] at run
  · cases p
    · rw [slots_events_of_runs C replay on]
      rfl
    all_goals exact absurd (active (by decide)) (by rw [idle]; decide)

/-- **The `prices` field of the carry-less product's proof** (`CarrylessParts.proof`), from the
ledger rows: at each supported shape where the slots run, the slots' rows are the product's
ledger rows (`LedgerRowsAt`). -/
theorem prices_of_rows (support : SupportFlags)
    (rows : ∀ s, SupportedShape support s → runs s = true → C.LedgerRowsAt s) :
    ∀ s, SupportedShape support s →
      AddonPricesMatch H (C.slots replay).semantics.addon (C.slots replay).contents s :=
  fun s supported => C.pricesMatch_of_rows replay (rows s supported)

end CarrylessParts

end BinaryJoltQed.Piop.Composition.Full.Spine
