import BinaryJoltQed.Piop.Composition.Full.Interface.AddonPricing

/-!
# The add-on rows inside the cycle stage

The ledger writes the cycle stage as one list of rows. Inside it sit the rows of two add-on
exchanges: the Xbigint records and, for each product, its count, advice check and read
coefficients. This file cuts the cycle stage's rows into four parts, so that each add-on's
rows are the ones its pricing theorem names.

The parts are the host's cycle rows, the Xbigint record rows, the rows of each product in turn
(`productReadsEvents`), then the M coverage rows (`FullShape.cycleEvents_eq`).

## Main definitions

* `cycleHostRows`: the link phase, the batching, the cycle Sum-check, its exit and the crossing
  weights.
* `cycleCoverageRows`: the coverage check and the M pointer certificate.

## Main results

* `lift_productRows`: the product rows of the ledger are `productReadsEvents`, product by product.
* `FullShape.cycleEvents_eq`: the cycle stage is its four parts in order.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Ledger (group)
open Ledger.Full (FullShape lift)

/-- **The product rows of the ledger are the rows of each product's exchange.** For each product
in turn, the ledger absorbs its count, checks its advice and draws its read coefficients. Lifted
to full rows, these are `productReadsEvents` of each product.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` -/
theorem lift_productRows (products : List (Ledger.Epoch1.Product × Ledger.Epoch1.ProductShape)) :
    lift (products.flatMap fun (product, dims) =>
        [.absorb (.productCount product), .check (.productAdvice product)] ++
          Ledger.Epoch1.plainLinear (.productReads product) dims.reads) =
      products.flatMap fun (product, dims) => productReadsEvents product dims.reads := by
  simp only [lift, List.map_flatMap]
  rfl

namespace FullShape

variable (full : FullShape)

/-- **The host's rows of the cycle stage.** The link phase, the absorb of the cycle inputs when
some port or crossing sends them, the batching, the cycle Sum-check, its exit and the crossing
weights. These are the rows before the add-ons' rows.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` -/
def cycleHostRows : List Ledger.Epoch1.Event :=
  Ledger.Epoch1.draw .link (.phase 1) [full.linkGroups] ++
    (if full.ports.isEmpty && full.base.crossings.isEmpty then [] else [.absorb .cycleInputs]) ++
    Ledger.Epoch1.plainLinear (.batching .cycles) (5 + full.cycleMembers.length) ++
    Ledger.Epoch1.sumcheck ⟨.cycles, .binary, full.base.logT, 5, full.cycleMembers, [], []⟩ ++
    full.base.exit .cycles ++
    Ledger.Epoch1.plainLinear .straddleWeights full.base.crossings.length

/-- **The M coverage rows after the products.** The coverage check, then for a reserved M table
the absorb of its coverage and its pointer certificate phase. These are the last rows of the
cycle stage.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` -/
def cycleCoverageRows : List Ledger.Epoch1.Event :=
  [.check .coverage] ++
    full.base.reserved.toList.flatMap fun bridge =>
      .absorb .coverage :: Ledger.Epoch1.draw .pointerCertificate (.phase 1) [bridge.sharedGroups]
        ((.recordCoefficients, bridge.sourceCount + 1) ::
          if bridge.readCount = 0 then [] else [(.columnReads, bridge.readCount)])

/-- **The cycle stage is its four parts in order.** First the host's cycle rows, then the Xbigint
record rows when Xbigint has records, then each product's exchange rows, then the M coverage
rows. Each add-on part is the row list that its pricing theorem names:
`bigintRecords_exactlyPricedBy` and `productReads_exactlyPricedBy`.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` -/
theorem cycleEvents_eq :
    full.cycleEvents =
      lift (cycleHostRows full) ++ (full.bigint.map Ledger.Full.BigintRecords.recordEvents).getD [] ++
        (full.base.products.flatMap fun (product, dims) =>
          productReadsEvents product dims.reads) ++
        lift (cycleCoverageRows full) := by
  rw [← lift_productRows]
  simp only [Ledger.Full.FullShape.cycleEvents, cycleHostRows, cycleCoverageRows,
    Ledger.Full.lift_append, List.append_assoc]

end FullShape

end BinaryJoltQed.Piop.Composition.Full
