import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.PortBatchShape
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Inputs.Assembly

/-!
# The port batch's members and families, from the shape

A port batch of a full shape (`FullPortBatch`) carries two laws: its add-on claims host the
shape's members before the ports (`AddonMembersOf`), and its port contracts are the shape's port
families (`PortFamiliesOf`). This file reduces each law to one fact per component.

* The members before the ports split by add-on, in Rust's order (`addonInventory`,
  `addonMembers_eq_flatMap`): Keccak early members, the M record member, the GF product member,
  the CL product member, the Xbigint record members. The add-on claims host the shape's members
  when each add-on hosts its own list (`addonMembersOf_of_inventory`).
* The port families of a shape are listed with their names, in key order (`shapePortFamilies`):
  the listed Keccak partitions, short first, the occupied Xbigint classes in catalogue order, then
  the occupied crossing families, load first. Their rows are the ledger's
  (`shapePortFamilies_rows`). The port contracts are the shape's families when each named
  family's contract has its row (`portFamiliesOf_shape`).

The per-component facts (`AddonHostsInventory`, `ContractHasRow`) stay premises here. The
crossing contracts have their rows (`crossingContract_hasRow_shape`), and the Keccak early claims
are supplied (`XkeccakPart`), but no result identifies the Keccak members with the inventory, and
Lean has no Xbigint record claims among the add-on parts and no Keccak or Xbigint port contract
yet.

Rust: `stages/memory/bytecode/verify.rs::Shape` (its senders: Keccak, integer, binary,
bigint, then the ports),
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs:191-196` (the senders in that order),
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::rounds` (GF before CL, positive capacity
only),
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/pipeline.rs:225-230` (`draw_parameters`,
one slice per family).

## Main definitions

* `addonInventory`: the members that each add-on hosts before the ports.
* `AddonHostsInventory`: an add-on's claims have its listed members.
* `keccakPortId`, `crossingPortId`, `shapePortFamilies`: the shape's port families with their
  names and rows.
* `ContractHasRow`: a family's contract draws and hosts as its row says.

## Main results

* `addonMembersOf_of_inventory`, `portFamiliesOf_of_rows`, `portFamiliesOf_shape`.
* `AddonClaims.precedingShapes_of_gfSlot`, `AddonClaims.precedingShapes_of_clSlot`,
  `addonMembersOf_of_gfSlot`: with both binary products, the GF member precedes the CL member,
  as in Rust, whichever holds the record slot.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive
open Ledger.Full (FullShape)
open Ledger (GroupKind)
open Reduce.Ports.General (PortFamilyContract groupDrawCount)
open Ports (PortId)
open Binary (BinaryView DigitPointer BinaryHost)
open Schedule (Addon AddonClaims BytecodeStatement bytecodeAddons familyOccupied)
open Spec.Full.Epoch1 (Shape LedgerInputParts)

/-! ### The members before the ports, per add-on -/

/-- **The members that one add-on hosts before the ports**, as the full shape lists them: the
early members of each occupied Keccak partition, the reserved M table's record member, the
occupied GF and CL products' record members, and each occupied Xbigint class's record members.
Zicclsm hosts its members only through the crossing port families.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (the host inputs),
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::rounds` -/
def addonInventory (full : FullShape) : Addon → List (List ℕ)
  | .xkeccak => full.keccakPartitions.flatMap (·.2.earlyMembers)
  | .m => full.base.reserved.toList.map Ledger.BridgePlan.degrees
  | .xgf128 => full.base.gf.toList.flatMap (·.bytecodeMembers)
  | .zbc => full.base.cl.toList.flatMap (·.bytecodeMembers)
  | .xbigint => full.bigintClasses.flatMap (·.recordMembers)
  | .zicclsm => []

/-- **The shape's members before the ports are each add-on's members, in Rust's order**: Keccak,
M, GF, CL, Xbigint. The products' members are the GF product's, then the CL product's.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::Shape` -/
theorem addonMembers_eq_flatMap (full : FullShape) :
    addonMembers full = bytecodeAddons.flatMap (addonInventory full) := by
  have products : full.base.products.flatMap (·.2.bytecodeMembers) =
      full.base.gf.toList.flatMap (·.bytecodeMembers) ++
        full.base.cl.toList.flatMap (·.bytecodeMembers) := by
    rw [Ledger.Epoch1.ReplayShape.products, List.flatMap_append]
    cases full.base.gf <;> cases full.base.cl <;> rfl
  simp only [addonMembers, products, bytecodeAddons, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, addonInventory, List.append_assoc]

section Laws

variable {O : OracleBundle} {view : BinaryView O} {outerSpec joinSpec spec : OracleProtocolSpec}
  {digits : DigitPointer O view.logT} {writes : Bool} {cfg : Bytecode.Configuration}
  {host : BinaryHost view (view.recordDrawCount digits writes) outerSpec joinSpec spec}

/-- **An add-on's claims have the members the shape lists for it**, record member included when
the add-on holds the record slot.

Unproved for Xkeccak and Xbigint: Lean has no Keccak early or Xbigint record claims yet. For a
binary product it says that the record member's degrees are the product's masked record degrees.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (the host inputs),
`crates/binary-jolt-verifier/src/stages/link/binary.rs::BinaryRecordShape::degrees` -/
def AddonHostsInventory (full : FullShape)
    (A : AddonClaims (O := O) cfg (BytecodeStatement host)) (a : Addon) : Prop :=
  memberDegrees (A.addonShapes a) = addonInventory full a

/-- **The add-on claims host the shape's members before the ports when each add-on of the batch
hosts its own.** -/
theorem addonMembersOf_of_inventory (full : FullShape)
    (A : AddonClaims (O := O) cfg (BytecodeStatement host))
    (h : ∀ a ∈ bytecodeAddons, AddonHostsInventory full A a) : AddonMembersOf full A := by
  rw [AddonMembersOf, AddonClaims.precedingShapes, addonMembers_eq_flatMap, memberDegrees,
    List.map_flatMap]
  exact List.flatMap_congr h

/-- **A family's contract draws and hosts as its row says**: as many parameters as the row's
groups, and members with the row's degree lists.

Proved for the crossing contracts at the rows of a shape's occupied crossing families
(`crossingContract_hasRow_shape`). Unproved for Keccak and Xbigint families: Lean has no Keccak
or Xbigint port contract yet.
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/draws.rs::family_parameter_groups`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::with_port_members` -/
def ContractHasRow (contract : PortFamilyContract O (BytecodeStatement host))
    (row : List GroupKind × List (List ℕ)) : Prop :=
  contract.drawCount = groupDrawCount row.1 ∧ memberDegrees contract.shapes = row.2

/-- **The port contracts are the shape's port families** when the named families have the
ledger's rows in order and each family's contract has its row. -/
theorem portFamiliesOf_of_rows (full : FullShape)
    (contracts : PortId → PortFamilyContract O (BytecodeStatement host))
    (entries : List (PortId × (List GroupKind × List (List ℕ))))
    (rows : entries.map Prod.snd = portFamilyRows full)
    (h : ∀ e ∈ entries, ContractHasRow (contracts e.1) e.2) :
    PortFamiliesOf full contracts (entries.map Prod.fst) := by
  rw [PortFamiliesOf, ← rows, List.map_map, List.map_map]
  exact List.map_congr_left fun e he => Prod.ext (h e he).1 (h e he).2

/-! ### Both binary products

Rust hosts one product member per binary product family with positive record capacity, the GF
product (Xgf128) before the CL product (Zbc). The Lean batch types one of them as the binary
segment's record member (`Schedule.RecordSlot`) and hosts the other among its add-on's claims.
The add-ons' order puts Xgf128 before Zbc whichever product holds the slot, so the hosted list
has Rust's members in Rust's order; only the second member's typing is weaker.
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::rounds`,
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::outer_stream` (the
product endpoints in that order),
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (one host input per product) -/

namespace Schedule.AddonClaims

variable (A : AddonClaims (O := O) cfg (BytecodeStatement host))

/-- **The members before the ports, add-on by add-on**: Xkeccak, M, Xgf128, Zbc, Xbigint. -/
theorem precedingShapes_eq_addons :
    A.precedingShapes = A.addonShapes .xkeccak ++ A.addonShapes .m ++ A.addonShapes .xgf128 ++
      A.addonShapes .zbc ++ A.addonShapes .xbigint := by
  simp only [Schedule.AddonClaims.precedingShapes, bytecodeAddons, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc]

/-- The add-on that holds the record slot hosts the record member between its claims. -/
theorem addonShapes_of_slot {r : Schedule.RecordSlot (O := O) cfg (BytecodeStatement host)}
    (h : A.record = some r) :
    A.addonShapes r.product =
      r.beforeShapes ++ Schedule.recordShape view digits writes :: r.afterShapes := by
  rw [Schedule.AddonClaims.addonShapes, h]
  exact ite_eq_left rfl

/-- Every other add-on hosts its own claims. -/
theorem addonShapes_of_other {r : Schedule.RecordSlot (O := O) cfg (BytecodeStatement host)}
    (h : A.record = some r) {a : Addon} (other : a ≠ r.product) :
    A.addonShapes a = A.shapes a := by
  rw [Schedule.AddonClaims.addonShapes, h]
  exact ite_eq_right other

/-- **With the record slot on the GF product, the CL product's member follows it**: the members
before the ports are the Keccak and M claims, the GF claims around the record member, the CL
claims (which hold the CL product's member), then the Xbigint claims. -/
theorem precedingShapes_of_gfSlot {r : Schedule.RecordSlot (O := O) cfg (BytecodeStatement host)}
    (h : A.record = some r) (gf : r.product = .xgf128) :
    A.precedingShapes = A.shapes .xkeccak ++ A.shapes .m ++
      (r.beforeShapes ++ Schedule.recordShape view digits writes :: r.afterShapes) ++
      A.shapes .zbc ++ A.shapes .xbigint := by
  rw [precedingShapes_eq_addons, ← gf, A.addonShapes_of_slot h,
    A.addonShapes_of_other h (a := .xkeccak) (by rw [gf]; decide),
    A.addonShapes_of_other h (a := .m) (by rw [gf]; decide),
    A.addonShapes_of_other h (a := .zbc) (by rw [gf]; decide),
    A.addonShapes_of_other h (a := .xbigint) (by rw [gf]; decide)]

/-- **With the record slot on the CL product, the GF product's member precedes it**: the members
before the ports are the Keccak and M claims, the GF claims (which hold the GF product's member),
the CL claims around the record member, then the Xbigint claims. -/
theorem precedingShapes_of_clSlot {r : Schedule.RecordSlot (O := O) cfg (BytecodeStatement host)}
    (h : A.record = some r) (cl : r.product = .zbc) :
    A.precedingShapes = A.shapes .xkeccak ++ A.shapes .m ++ A.shapes .xgf128 ++
      (r.beforeShapes ++ Schedule.recordShape view digits writes :: r.afterShapes) ++
      A.shapes .xbigint := by
  rw [precedingShapes_eq_addons, ← cl, A.addonShapes_of_slot h,
    A.addonShapes_of_other h (a := .xkeccak) (by rw [cl]; decide),
    A.addonShapes_of_other h (a := .m) (by rw [cl]; decide),
    A.addonShapes_of_other h (a := .xgf128) (by rw [cl]; decide),
    A.addonShapes_of_other h (a := .xbigint) (by rw [cl]; decide)]

end Schedule.AddonClaims

/-- The GF product's members before the ports: its one record member. -/
theorem addonInventory_xgf128 {full : FullShape} {g : Ledger.Epoch1.ProductShape}
    (hg : full.base.gf = some g) : addonInventory full .xgf128 = g.bytecodeMembers := by
  rw [addonInventory, hg]
  rfl

/-- The CL product's members before the ports: its one record member. -/
theorem addonInventory_zbc {full : FullShape} {c : Ledger.Epoch1.ProductShape}
    (hc : full.base.cl = some c) : addonInventory full .zbc = c.bytecodeMembers := by
  rw [addonInventory, hc]
  rfl

/-- **With both products occupied and the record slot on the GF product, the add-on claims host
the shape's members** when the Keccak, M and Xbigint claims host theirs, the GF claims are the
record member alone with the GF product's degrees, and the CL claims have the CL product's
member. The CL member is the one Rust hosts second; Lean hosts it as a Zbc claim. -/
theorem addonMembersOf_of_gfSlot (full : FullShape)
    (A : AddonClaims (O := O) cfg (BytecodeStatement host))
    {r : Schedule.RecordSlot (O := O) cfg (BytecodeStatement host)}
    {g c : Ledger.Epoch1.ProductShape} (h : A.record = some r) (gf : r.product = .xgf128)
    (hg : full.base.gf = some g) (hc : full.base.cl = some c)
    (keccak : AddonHostsInventory full A .xkeccak) (m : AddonHostsInventory full A .m)
    (bigint : AddonHostsInventory full A .xbigint)
    (record : memberDegrees (r.beforeShapes ++ Schedule.recordShape view digits writes ::
      r.afterShapes) = g.bytecodeMembers)
    (second : memberDegrees (A.shapes .zbc) = c.bytecodeMembers) : AddonMembersOf full A := by
  rw [AddonMembersOf, A.precedingShapes_of_gfSlot h gf, addonMembers_eq_flatMap]
  rw [AddonHostsInventory, A.addonShapes_of_other h (by rw [gf]; decide)] at keccak m bigint
  simp only [bytecodeAddons, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    memberDegrees, List.map_append] at keccak m bigint record second ⊢
  rw [keccak, m, record, second, bigint, addonInventory_xgf128 hg, addonInventory_zbc hc,
    List.append_assoc, List.append_assoc, List.append_assoc]

end Laws

/-! ### The port families of a shape -/

/-- The port family of a Keccak partition: the short partition is `sponge = false`.
`crates/binary-jolt-arith/src/keccak.rs::KeccakPartition::index` -/
def keccakPortId : Ledger.Full.Partition → PortId
  | .short => .keccak false
  | .sponge => .keccak true

/-- The port family of a crossing family.
`crates/binary-jolt-arith/src/straddle.rs::Family::ram_port_id` -/
def crossingPortId : Spec.StraddleFamily → PortId
  | .load => .straddleLoad
  | .store => .straddleStore

/-- **The Keccak port families of a full shape** with their names and rows: the occupied
partitions, short first. -/
def keccakFamilies (full : FullShape) : List (PortId × (List GroupKind × List (List ℕ))) :=
  full.keccakPartitions.map fun partition =>
    (keccakPortId partition.1, (partition.2.port.parameters, partition.2.port.members))

/-- **The crossing families of a full shape** with their names and rows, load first. -/
def crossingFamilies (full : FullShape) :
    List (PortId × (List GroupKind × List (List ℕ))) :=
  full.base.crossings.map fun crossing =>
    (crossingPortId crossing.1, (crossingParameters full crossing.1 crossing.2,
      Ledger.Epoch1.crossingMembers full.base.cycleDigits full.base.baseDigits crossing.1
        crossing.2))

/-- **The port families of a shape**, in key order, each with its name and its row (parameter
kinds, member degree lists): the occupied Keccak partitions, short first; the occupied Xbigint
classes in catalogue order, when Xbigint is occupied; then the occupied crossing families, load
first. The Keccak and Xbigint rows are the parts' port families.
`crates/binary-jolt-verifier/src/stages/router/cycles/ports.rs::PortLinks::new`,
`crates/binary-jolt-verifier/src/statement/bigint.rs::FamilyDescriptor::place_classes`,
`crates/binary-jolt-verifier/src/hosting.rs::Hosting::with_straddle_draws` -/
def shapePortFamilies (s : Shape) (parts : LedgerInputParts) :
    List (PortId × (List GroupKind × List (List ℕ))) :=
  keccakFamilies (s.ledgerShape (s.ledgerInputs parts)) ++
    ((if familyOccupied s .bigint then Integer.occupiedBigint s.bigintCounts else []).map
      fun call => (PortId.ofBigint call,
        ((parts.bigint.port call).parameters, (parts.bigint.port call).members))) ++
    crossingFamilies (s.ledgerShape (s.ledgerInputs parts))

/-- **The shape's named port families have the ledger's rows**, in order. -/
theorem shapePortFamilies_rows (s : Shape) (parts : LedgerInputParts) :
    (shapePortFamilies s parts).map Prod.snd =
      portFamilyRows (s.ledgerShape (s.ledgerInputs parts)) := by
  rw [shapePortFamilies, portFamilyRows, FullShape.ports, List.map_append, List.map_append,
    List.map_append]
  congr 1
  · congr 1
    · simp only [keccakFamilies, List.map_map]
      rfl
    · simp only [List.map_map, FullShape.bigintClasses, Shape.ledgerShape]
      cases familyOccupied s .bigint
      · rfl
      · simp only [↓reduceIte, Option.map_some, Option.getD_some, Shape.ledgerInputs,
          Shape.bigintRecords, List.map_map]
        rfl
  · simp only [crossingFamilies, List.map_map]
    rfl

variable {O : OracleBundle} {view : BinaryView O} {outerSpec joinSpec spec : OracleProtocolSpec}
  {digits : DigitPointer O view.logT} {writes : Bool}
  {host : BinaryHost view (view.recordDrawCount digits writes) outerSpec joinSpec spec}

/-- **The port contracts are the shape's port families** when each family the shape names has a
contract with its row. The batch lists the families in the shape's key order. -/
theorem portFamiliesOf_shape (s : Shape) (parts : LedgerInputParts)
    (contracts : PortId → PortFamilyContract O (BytecodeStatement host))
    (h : ∀ e ∈ shapePortFamilies s parts, ContractHasRow (contracts e.1) e.2) :
    PortFamiliesOf (s.ledgerShape (s.ledgerInputs parts)) contracts
      ((shapePortFamilies s parts).map Prod.fst) :=
  portFamiliesOf_of_rows _ contracts _ (shapePortFamilies_rows s parts) h

end BinaryJoltQed.Piop.Composition.Full
