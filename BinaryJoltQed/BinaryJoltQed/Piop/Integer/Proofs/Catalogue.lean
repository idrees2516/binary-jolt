import BinaryJoltQed.Piop.Integer.Defs.Catalogue
import BinaryJoltQed.Spec.Defs.PortIdFacts

/-!
# Properties of the class catalogue

The catalogue of `Piop/Integer/Defs/Catalogue.lean` reuses three existing definitions: the M
classes, the Xbigint class relation and the port catalogue's flavour order. This file proves that
they fit together as Rust's catalogue does.

## Main statements

* `catalogue_default`: the default version uses exactly the M classes.
* `number_catalogue`: in each version, every class's number is its position.
* `bigintFlavour_val`: the port catalogue's flavour index is the instruction index of
  `Ext/Bigint`, which the class relation numbers by.
* `bigintCatalogue_getElem`: each Xbigint instruction sits at its flavour index.
* `mem_bigintCatalogue`, `bigintCatalogue_nodup`: every instruction appears once.
* `logicalBits_m`, `logicalBits_bigint`: the logical bits agree with Rust's descriptors.
* `LedgerFollowsCatalogue.length_classes`: the ledger has one class per occupied class.
-/

namespace BinaryJoltQed.Piop.Integer

open Records (MOpcode)
open Ext.Bigint (Call)

/-- **The default version uses exactly the thirteen M classes**, in opcode order.
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_m` -/
theorem catalogue_default : BitzVersion.default.catalogue = MOpcode.all.map .m := rfl

/-- **The Xbigint version extends the default catalogue** by the ten Xbigint classes.
`crates/binary-jolt-verifier/src/bitz/plan/catalog.rs::IntegerClass::ALL` -/
theorem catalogue_xbigint :
    BitzVersion.xbigint.catalogue =
      BitzVersion.default.catalogue ++ bigintCatalogue.map .bigint := rfl

/-- **Every class's number is its position in the catalogue**, in both versions. Rust checks the
same at compile time for its dense discriminants.
`crates/binary-jolt-verifier/src/bitz/plan/catalog.rs::IntegerClass::ALL` -/
theorem number_catalogue (version : BitzVersion) :
    version.catalogue.map CatalogueClass.number = List.range version.catalogue.length := by
  cases version <;> decide

/-- **The port catalogue's flavour index is the instruction index** that the class relation uses
for its class number. Both follow `BigintFlavour::index`.
`crates/binary-jolt-xbigint/src/lib.rs::BigintFlavour::index` -/
theorem bigintFlavour_val (call : Call) : (Ports.bigintFlavour call).val = call.index := by
  cases call <;> rename_i modulus <;> cases modulus <;> rfl

/-- **Each Xbigint instruction sits at its flavour index** in the Xbigint catalogue. -/
theorem bigintCatalogue_getElem (call : Call) : bigintCatalogue[call.index]? = some call := by
  cases call <;> rename_i modulus <;> cases modulus <;> rfl

/-- Every Xbigint instruction is in the Xbigint catalogue. -/
theorem mem_bigintCatalogue (call : Call) : call ∈ bigintCatalogue :=
  List.mem_of_getElem? (bigintCatalogue_getElem call)

/-- The Xbigint catalogue lists each instruction once. -/
theorem bigintCatalogue_nodup : bigintCatalogue.Nodup := by
  decide

/-- **The number of an Xbigint class** is 13 plus its flavour index in the port catalogue.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::class_id` -/
theorem number_bigint (call : Call) :
    (CatalogueClass.bigint call).number = 13 + (Ports.bigintFlavour call).val := by
  rw [bigintFlavour_val]; rfl

/-- **The logical bits of the M classes** agree with Rust's descriptors: 256 for the four
products, 258, 257, 320 and 257 for the four divisions, and half-width values for the W forms.
`crates/binary-jolt-verifier/src/bitz/plan/catalog.rs::IntegerClass::descriptor` -/
theorem logicalBits_m :
    MOpcode.all.map (fun opcode => (CatalogueClass.m opcode).logicalBits) =
      [256, 256, 256, 256, 258, 257, 320, 257, 128, 130, 129, 160, 129] := by
  decide

/-- **The logical bits of the Xbigint classes** agree with Rust's descriptors: $3 \cdot 256 + 513$
for `MULMOD` and $4 \cdot 256$ for `INVMOD`.
`crates/binary-jolt-verifier/src/bitz/plan/catalog.rs::IntegerClass::descriptor` -/
theorem logicalBits_bigint (call : Call) :
    (CatalogueClass.bigint call).logicalBits =
      match call with
      | .mulmod _ => 3 * 256 + 513
      | .invmod _ => 4 * 256 := by
  cases call <;> rfl

/-- **The ledger has one class per occupied Xbigint class**, so its relation numbers run over
the occupied classes. -/
theorem LedgerFollowsCatalogue.length_classes {records : Ledger.Full.BigintRecords}
    {counts : Call → Nat} {shape : Call → Ledger.Full.BigintClass}
    (follows : LedgerFollowsCatalogue records counts shape) :
    records.classes.length = (occupiedBigint counts).length := by
  rw [follows, List.length_map]

/-- **An occupied class is in the ledger**, as the entry of its instruction. -/
theorem LedgerFollowsCatalogue.mem_classes {records : Ledger.Full.BigintRecords}
    {counts : Call → Nat} {shape : Call → Ledger.Full.BigintClass}
    (follows : LedgerFollowsCatalogue records counts shape) {call : Call}
    (occupied : 0 < counts call) : shape call ∈ records.classes := by
  rw [follows]
  exact List.mem_map_of_mem (List.mem_filter.mpr ⟨mem_bigintCatalogue call, by simpa⟩)

end BinaryJoltQed.Piop.Integer
