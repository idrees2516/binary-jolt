import BinaryJoltQed.Piop.Bigint.Defs.Class
import BinaryJoltQed.Piop.Integer.Defs.Version
import BinaryJoltQed.Piop.Ledger.Defs.Full.Schedule
import BinaryJoltQed.Spec.Defs.PortId

/-!
# The class catalogue of the integer argument

The integer argument checks records of several classes. Each class has a number, its logical
bits and its rank-one equations. The catalogue lists the classes in number order. The thirteen
M classes come first, in opcode order. The ten Xbigint classes follow, in flavour order. The
default version uses the M classes only. The Xbigint version uses the whole catalogue.

This file adds no new class data. It reuses the existing definitions.

* An M class is `MOpcode.integerClass` (`Piop/Integer/Records/Defs/Class.lean`).
* An Xbigint class is the class relation of `Piop/Bigint/Defs/Class.lean`, with its number
  `Bigint.classId`.
* The flavour order is the port catalogue's `Ports.bigintCall` (`Spec/Defs/PortId.lean`).
* The ledger's `BigintRecords` (`Piop/Ledger/Defs/Full/Schedule.lean`) lists the occupied Xbigint
  classes in catalogue order. `LedgerFollowsCatalogue` states that order.

## Main definitions

* `CatalogueClass`: one class of the catalogue.
* `CatalogueClass.number`, `CatalogueClass.logicalBits`, `CatalogueClass.equations`: its data.
* `bigintCatalogue`: the ten Xbigint classes in flavour order.
* `BitzVersion.catalogue`: the classes that a version uses.
* `occupiedBigint`, `LedgerFollowsCatalogue`: the occupied Xbigint classes and the ledger's
  order of them.

## Main statements

The properties are proved in `Piop/Integer/Proofs/Catalogue.lean`.
-/

namespace BinaryJoltQed.Piop.Integer

open Records (MOpcode RankOneEquation)
open Ext.Bigint (Call)

/-- **One class of the integer catalogue**: an M opcode or an Xbigint instruction.
`crates/binary-jolt-verifier/src/bitz/plan/catalog.rs::IntegerClass` -/
inductive CatalogueClass
  /-- The class of an M opcode. -/
  | m (opcode : MOpcode)
  /-- The class of an Xbigint instruction. -/
  | bigint (call : Call)
  deriving DecidableEq

namespace CatalogueClass

/-- **The number of a class**: the opcode index for M, and 13 plus the flavour index for
Xbigint. It is the position of the class in the full catalogue.
`crates/binary-jolt-verifier/src/bitz/plan/catalog.rs::IntegerClass::ALL`,
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::class_id` -/
def number : CatalogueClass → Nat
  | .m opcode => opcode.index.val
  | .bigint call => Bigint.classId call

/-- **The logical bits of one record of the class**, as the class relation defines them.
`crates/binary-jolt-verifier/src/bitz/plan/catalog.rs::IntegerClass::descriptor` -/
def logicalBits : CatalogueClass → Nat
  | .m opcode => opcode.integerClass.logicalBits
  | .bigint call => Bigint.logicalBits call

/-- **The rank-one equations of the class**, as the class relation defines them.
`crates/binary-jolt-arith/src/integer/rv64m.rs::MOpcode::class`,
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::equations` -/
def equations : CatalogueClass → List RankOneEquation
  | .m opcode => opcode.integerClass.equations
  | .bigint call => Bigint.equations call

end CatalogueClass

/-- **The ten Xbigint classes in flavour order.** The port catalogue's map from flavour index to
instruction fixes the order.
`crates/binary-jolt-verifier/src/bitz/plan/catalog.rs::IntegerClass::BIGINT` -/
def bigintCatalogue : List Call :=
  (List.finRange 10).map Ports.bigintCall

/-- **The classes that a version uses, in catalogue order.** The default version uses the M
classes. The Xbigint version uses the M classes, then the Xbigint classes.
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_m`,
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_bigint_with_frontier` -/
def BitzVersion.catalogue : BitzVersion → List CatalogueClass
  | .default => MOpcode.all.map .m
  | .xbigint => MOpcode.all.map .m ++ bigintCatalogue.map .bigint

/-- **The occupied Xbigint classes**, in catalogue order: those with a positive count.
`crates/binary-jolt-verifier/src/statement/bigint.rs::place_classes` -/
def occupiedBigint (counts : Call → Nat) : List Call :=
  bigintCatalogue.filter fun call => decide (0 < counts call)

/-- **The ledger lists the occupied Xbigint classes in catalogue order.** `shape` gives the
ledger entry of each class: its record exponent, certificate, members and port family.
Read it as: the ledger's classes are the occupied classes, each replaced by its entry.
`crates/binary-jolt-verifier/src/statement/bigint.rs::place_classes`,
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
def LedgerFollowsCatalogue (records : Ledger.Full.BigintRecords) (counts : Call → Nat)
    (shape : Call → Ledger.Full.BigintClass) : Prop :=
  records.classes = (occupiedBigint counts).map shape

end BinaryJoltQed.Piop.Integer
