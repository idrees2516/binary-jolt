import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Derived
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Inputs.AdviceOpening
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Inputs.Arithmetic
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Inputs.BigintRecords
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Inputs.CycleMirrors
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Inputs.KeccakClaims

/-!
# The full ledger's inputs, from the shape

The full ledger reads the record `LedgerInputs`. This file assembles one value of it from the
shape. Each field is computed from the shape as far as the present Lean layers allow. The parts
that no Lean layer computes stay parameters, gathered in `LedgerInputParts`.

## What the shape gives

* `arithmetic`: the BitZ front of the joint plan, at the zero sampler run
  (`Shape.arithmeticInput`). The ledger's error is the same at every run
  (`Shape.ledgerError_arithmeticInputAt`).
* `adviceOpening`: every draw, from the advice schedule (`Shape.adviceOpening`).
* `keccakClaims`: the routed claims of the Keccak link (`Shape.keccakClaims`).
* `short`, `sponge`: the local exponent and the cycle pointer's mirror count of each partition
  (`Shape.keccakLedgerPartition`, `Shape.keccakPartitionParts`).
* `bigint`: the occupied classes in catalogue order, their record exponents and the pushed
  weights (`Shape.bigintRecords`).

## What stays a parameter

* The Keccak port families' claims, and each partition's early members and port family.
* Each Xbigint class's certificate, members and port family, and the record phase's endpoints,
  increment and family claims.

## Main definitions

* `LedgerInputParts`: the parameters.
* `Shape.ledgerInputs`: the ledger's inputs.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Piop.Ledger.Full (PortFamily)

/-- **The parts of the ledger's inputs that no Lean layer computes from the shape.**

* `keccakEarlyMembers`, `keccakPort`: each Keccak partition's early members and port family.
* `keccakPortClaims`: the claims of the Keccak port families.
* `bigint`: the Xbigint dimensions of `BigintRecordParts`. -/
structure LedgerInputParts where
  /-- Each Keccak partition's early bytecode members. -/
  keccakEarlyMembers : Bool → List (List ℕ)
  /-- Each Keccak partition's RAM port family. -/
  keccakPort : Bool → PortFamily
  /-- The tensor claims and deferred claim values of the Keccak port families. -/
  keccakPortClaims : ℕ
  /-- The Xbigint dimensions other than the classes' order and exponents. -/
  bigint : BigintRecordParts

/-- **The full ledger's inputs, from the shape and the parts.**

* `arithmetic` is the BitZ front of the shape's joint plan (`Shape.arithmeticInput`).
* `short` and `sponge` are the ledger partitions at the header's Keccak capacities, with the
  cycle pointer's mirror count from the trace exponent (`Shape.keccakPartitionParts`).
* `keccakClaims` is the routed claims plus the parts' port claims.
* `bigint` is the occupied Xbigint classes in catalogue order.
* `adviceOpening` is the draws of the advice schedule.

Read `s.ledgerInputs parts`. Pass it to `Shape.ledgerShape`.

`crates/binary-jolt-verifier/src/bitz/piop/layout.rs::IntegerLayout::from_bigint_plan`,
`crates/binary-jolt-verifier/src/statement/bigint.rs::FamilyDescriptor::place_classes`,
`crates/binary-jolt-arith/src/keccak.rs::KeccakNative::new`,
`crates/binary-jolt-verifier/src/advice/mod.rs::AdviceRegion::schedule` -/
def Shape.ledgerInputs (s : Shape) (parts : LedgerInputParts) : LedgerInputs where
  arithmetic := s.arithmeticInput
  short := s.keccakLedgerPartition
    (s.keccakPartitionParts parts.keccakEarlyMembers parts.keccakPort) false
  sponge := s.keccakLedgerPartition
    (s.keccakPartitionParts parts.keccakEarlyMembers parts.keccakPort) true
  keccakClaims := s.keccakClaims parts.keccakPortClaims
  bigint := s.bigintRecords parts.bigint
  adviceOpening := s.adviceOpening

end BinaryJoltQed.Spec.Full.Epoch1
