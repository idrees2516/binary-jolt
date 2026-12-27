import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Inputs.BigintRecords
import BinaryJoltQed.Piop.Bigint.Proofs.Registration

/-!
# The ledger's Xbigint records follow the catalogue

The Xbigint records of `Shape.bigintRecords` list the occupied classes in catalogue order. This
file proves the catalogue law `Integer.LedgerFollowsCatalogue` for them, and its restatement over
the registered classes.

## Main results

* `Shape.bigintRecords_followsCatalogue`: the catalogue law at the header's capacities.
* `Shape.bigintRecords_classes`: the ledger lists the registered classes, each replaced by its
  ledger entry.
* `Shape.bigintRecords_pushed`: each listed class pushes two weights.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

/-- **The ledger's Xbigint classes are the occupied classes in catalogue order.** The counts are
the header's declared capacities, and each class is replaced by `Shape.bigintClass`.

`crates/binary-jolt-verifier/src/statement/bigint.rs::FamilyDescriptor::place_classes` -/
theorem Shape.bigintRecords_followsCatalogue (s : Shape) (parts : BigintRecordParts) :
    Piop.Integer.LedgerFollowsCatalogue (s.bigintRecords parts) s.bigintCounts
      (s.bigintClass parts) :=
  rfl

/-- **The ledger lists the registered Xbigint classes**, each replaced by its ledger entry. The
registration reads the header's capacity of each flavour.

`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
theorem Shape.bigintRecords_classes (s : Shape) (parts : BigintRecordParts) :
    (s.bigintRecords parts).classes =
      (Piop.Bigint.registration fun f => s.records.capacityOf (.bigint f)).map
        fun c => s.bigintClass parts c.call :=
  (Piop.Bigint.ledgerFollowsCatalogue_iff (fun f => s.records.capacityOf (.bigint f)) _ _).1
    (s.bigintRecords_followsCatalogue parts)

/-- **Each listed Xbigint class pushes two weights** in the record phase.

`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::pushed_count` -/
theorem Shape.bigintRecords_pushed (s : Shape) (parts : BigintRecordParts) :
    (s.bigintRecords parts).pushed = 2 * (s.bigintRecords parts).classes.length := by
  simp [Shape.bigintRecords, membershipSourceCount]

end BinaryJoltQed.Spec.Full.Epoch1
