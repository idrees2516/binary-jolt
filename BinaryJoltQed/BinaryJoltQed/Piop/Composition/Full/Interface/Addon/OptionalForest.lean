import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.FrontPricing

/-!
# The BitZ front with an optional exponent forest

Rust runs the exponent forest only when the levels have a terminal level. Without one,
`open_root` returns no root, and the front draws no combination. The library's spec of the
whole front, `Integer.fullBitzFrontProtocolSpec`, takes a schedule, so it always runs a forest.
This file states the front as a function of an optional schedule, and prices the case without
a forest by its ledger rows.

Without a forest, Rust runs the prime phase and the front modulo $q$ in full. The auxiliary
source is absent, so no payload is sent. The terminal partials must be empty. Of the exponent
argument only the split values remain: the prover sends them, and the verifier binds them.
The column point, the asserted roots, the slot point, the layers, the leaves and the
combination are all skipped.

No admitted shape reaches this case. Rust builds every `ArithmeticShape` through
`ArithmeticShape::from_schedule`, which rejects levels with no terminal level
(`bitz/prepared.rs::ArithmeticShape::from_schedule`). The case is stated here so that the
front's spec covers every value of the optional schedule.

## Main definitions

* `optionalForestFrontProtocolSpec`: the front, with or without a forest.

## Main results

* `optionalForestFront_some`: with a schedule, it is the library's spec.
* `noForestFront_exactlyPricedBy`: without a forest, the front is exactly priced by its rows.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor
open Integer (PrimeSource IntegerSystem ExponentSchedule LeafSources)
open Ledger.Full (FullShape ArithmeticFront lift)

/-! ### The spec -/

/-- **The whole front, with or without an exponent forest.** With a schedule, it is
`Integer.fullBitzFrontProtocolSpec`. Without one, it is the prime phase, the front modulo $q$,
then the `splits` split values that the prover sends.

Read `splits` as Rust's `split_count` of the leaf schedule. Only the case without a forest
reads it.
`crates/binary-jolt-verifier/src/bitz/exponent/mod.rs::open_root`,
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_exponent` -/
def optionalForestFrontProtocolSpec (source : PrimeSource) (system : IntegerSystem)
    (sources : LeafSources) (splits : ℕ) :
    Option (ExponentSchedule system.logBits) → OracleProtocolSpec
  | some schedule => Integer.fullBitzFrontProtocolSpec source system schedule sources
  | none => FreeM.append (Integer.bitzFrontProtocolSpec source system) fun _ =>
      Integer.fieldValuesProtocolSpec splits

/-- **With a schedule, the front is the library's spec.** -/
theorem optionalForestFront_some (source : PrimeSource) (system : IntegerSystem)
    (sources : LeafSources) (splits : ℕ) (schedule : ExponentSchedule system.logBits) :
    optionalForestFrontProtocolSpec source system sources splits (some schedule) =
      Integer.fullBitzFrontProtocolSpec source system schedule sources :=
  rfl

/-! ### The pricing without a forest -/

/-- **Without a forest, the forest's rows are empty.** With Keccak on, the forest has no layer,
so the rows are the lone forest's rows, which are empty too. -/
theorem frontForestRows_of_none (full : FullShape) (front : Ledger.Epoch1.FrontShape)
    (absent : front.plan.toExponentSchedule = none) :
    FullShape.frontForestRows full front = [] := by
  have empty : lift front.exponentEvents = [] := by
    simp [Ledger.Epoch1.FrontShape.exponentEvents, absent]
  have flat : Ledger.Full.forestLayers front = 0 := by
    simp [Ledger.Full.forestLayers, absent]
  unfold FullShape.frontForestRows
  cases full.keccak with
  | none => exact empty
  | some _ => simp [flat, empty]

/-- **The front without a forest is exactly priced by its rows.** The prime phase and the front
modulo $q$ are priced as in the whole front. The auxiliary commitment rows have no node, and the
split values are a message.

* `xbigint` and `occupied` say that the front exists.
* `absent` says that the plan has no forest.
* `agrees` says that the spec's inputs give the ledger's dimensions.

`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream`,
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_exponent` -/
theorem noForestFront_exactlyPricedBy (full : FullShape) (arithmetic : ArithmeticFront)
    (xbigint : full.xbigint = true) (occupied : full.arithmetic = some arithmetic)
    (absent : arithmetic.front.plan.toExponentSchedule = none) (source : PrimeSource)
    (system : IntegerSystem) (sources : LeafSources) (splits : ℕ)
    (agrees : ModularAgrees arithmetic source system) :
    ExactlyPricedBy full.frontEvents
      (optionalForestFrontProtocolSpec source system sources splits none) := by
  rw [FullShape.frontEvents_eq full arithmetic xbigint occupied,
    frontForestRows_of_none full arithmetic.front absent, List.append_nil]
  exact ((prime_exactlyPricedBy arithmetic source agrees.prime).append fun _ =>
    integerArgument_exactlyPricedBy arithmetic system agrees.logRecords agrees.logBits
      agrees.equations).append fun _ =>
    nodeCount_fieldValues splits _ (length_ledgerNodes_auxiliaryCommitEvents arithmetic.front)

end BinaryJoltQed.Piop.Composition.Full
