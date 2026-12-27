import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.NoRecordBatch
import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.SlotView

/-!
# The port batch of a shape with no Keccak and no Xbigint

This file builds the port batch of a full shape (`FullPortBatch`) for an admitted shape whose
header lists no Keccak and no Xbigint record, with both of its laws proved: the add-on claims are
the shape's parts (`shapeAddons`), and the port families are the crossing families
(`crossingContracts`). No dimension is assumed. With a listed binary product the binary view is
the view of the product in the record slot, built from the shape (`recordSlotView`). With no
binary product the batch has no record member and takes no binary parameter. Its scheduled port
batch is then exactly priced by the ledger's rows (`shapePortBatch_exactlyPricedBy`, and
`shapePortBatch_exactlyPricedBy_of_none` with no binary product).

## Main definitions

* `shapeAddons`: the add-on claims of the shape.
* `shapePortBatch`, `shapePortBatchOfNone`: the port batch of the shape, with a listed binary
  product and with none.

## Main results

* `shapePortBatch_exactlyPricedBy`, `shapePortBatch_exactlyPricedBy_of_none`: its scheduled port
  batch is exactly priced.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Verifier.Transcript
open Ledger.Full (FullShape)
open Binary (BinaryView DigitPointer BinaryHost)
open Schedule (Addon AddonClaims BytecodeStatement ScheduledPortBatchOutput familyOccupied)
open Reduce.Ports.Epoch1 (Tables Input)
open Spec.Full.Epoch1 (Shape LedgerInputParts)

variable {B : OracleBundle} {view : BinaryView B} {outerSpec joinSpec spec : OracleProtocolSpec}
  {digits : DigitPointer B view.logT} {writes : Bool} {mirrors : Full.Epoch1.Mirrors} {s : Shape}

/-- With no Keccak record, the full shape has no Keccak partition. -/
theorem ledgerShape_keccak (inputs : Spec.Full.Epoch1.LedgerInputs)
    (keccak : familyOccupied s .keccak = false) : (s.ledgerShape inputs).keccak = none := by
  simp only [Shape.ledgerShape, keccak, Bool.false_eq_true, ↓reduceIte]

/-- With no Xbigint record, the full shape has no Xbigint class. -/
theorem ledgerShape_bigint (inputs : Spec.Full.Epoch1.LedgerInputs)
    (bigint : familyOccupied s .bigint = false) : (s.ledgerShape inputs).bigint = none := by
  simp only [Shape.ledgerShape, bigint, Bool.false_eq_true, ↓reduceIte]

/-- At an admitted shape, a listed GF product has Xgf128 enabled. -/
theorem gf_enabled (admitted : s.HeaderAdmitted mirrors) :
    s.ledgerBase.gf.isSome → Addon.xgf128.enabled s.configuration = true :=
  enabled_of_product (k := .gfMultiply) admitted.records.2

/-- At an admitted shape, a listed CL product has Zbc enabled. -/
theorem cl_enabled (admitted : s.HeaderAdmitted mirrors) :
    s.ledgerBase.cl.isSome → Addon.zbc.enabled s.configuration = true :=
  enabled_of_product (k := .carrylessMultiply) admitted.records.2

/-- **The add-on claims of an admitted shape**: the M table's record member, the CL product's own
record member when both products are listed, the early members of the Keccak partitions `k`
when Xkeccak is on (none by default), and the record slot of the listed products.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (the hosts before the ports) -/
def shapeAddons (admitted : s.HeaderAdmitted mirrors)
    (binary : BinaryHost view (view.recordDrawCount digits writes) outerSpec joinSpec spec)
    (m : MTableMember B (BytecodeStatement binary) s.ledgerBase.reserved)
    (p : SecondProductMember B (BytecodeStatement binary) s.ledgerBase.gf s.ledgerBase.cl)
    (k : XkeccakPart B (BytecodeStatement binary) := XkeccakPart.empty) :
    AddonClaims (O := B) s.configuration (BytecodeStatement binary) :=
  AddonClaims.ofParts (addonParts m p (k.gate (Addon.xkeccak.enabled s.configuration)))
    (addonParts_off (m_enabled_of_reserved admitted) (cl_enabled admitted) m p
      (XkeccakPart.gate_off k))
    (productSlot _ _ (gf_enabled admitted) (cl_enabled admitted))

section Value

variable (parts : LedgerInputParts) (admitted : s.HeaderAdmitted mirrors)
  (keccak : familyOccupied s .keccak = false) (bigint : familyOccupied s .bigint = false)
  {I σ : Type}
  (binary : BinaryHost view (view.recordDrawCount digits writes) outerSpec joinSpec spec)
  (dims : ∀ g ∈ s.ledgerBase.gf.or s.ledgerBase.cl, view.logRecords = g.recordBits ∧
    digits.layout.digitCount = g.digits)
  (m : MTableMember B (BytecodeStatement binary) s.ledgerBase.reserved)
  (p : SecondProductMember B (BytecodeStatement binary) s.ledgerBase.gf s.ledgerBase.cl)
  (tables : B.Data → Tables s.crossingGeometry)
  (input : BytecodeStatement binary → Input s.crossingGeometry)
  (bytecode : 0 < s.logKBytecode)
  (native : BytecodeStatement binary →
    Hosted.NativePart B (bytecodeNativeShape (s.ledgerShape (s.ledgerInputs parts)) bytecode))
  (nativeTargets : BytecodeStatement binary → Fin 1 → F128)
  (stmtOf : I → σ → BytecodeStatement binary)
  (merge : σ → ScheduledPortBatchOutput (shapeAddons admitted binary m p)
    (crossingContracts s.crossingGeometry tables input)
    ((shapePortFamilies s parts).map Prod.fst) s.ledgerBase.committed
    (shape := bytecodeNativeShape (s.ledgerShape (s.ledgerInputs parts)) bytecode) → σ)

/-- The port batch of the shape at any binary view whose dimensions are those of the product in
the record slot. `shapePortBatch` and `shapePortBatchOfNone` give the view. -/
private def shapePortBatchAt :
    FullPortBatch (s.ledgerShape (s.ledgerInputs parts)) I B σ where
  view := view
  outerSpec := outerSpec
  joinSpec := joinSpec
  spec := spec
  digits := digits
  writes := writes
  cfg := s.configuration
  binary := binary
  addons := shapeAddons admitted binary m p
  contracts := crossingContracts s.crossingGeometry tables input
  ids := (shapePortFamilies s parts).map Prod.fst
  bytecode := bytecode
  native := native
  nativeTargets := nativeTargets
  stmtOf := stmtOf
  merge := merge
  addon_members :=
    addonMembersOf_products (ledgerShape_keccak (s.ledgerInputs parts) keccak)
      (ledgerShape_bigint (s.ledgerInputs parts) bigint) (gf_enabled admitted)
      (cl_enabled admitted) m p _ (XkeccakPart.gate_empty _)
      (addonParts_off (m_enabled_of_reserved admitted) (cl_enabled admitted) m p
        (XkeccakPart.gate_off _)) dims
  port_families := portFamiliesOf_crossings s parts keccak bigint tables input

/-- With neither binary product listed, the add-on claims of the shape host no record member. -/
theorem shapeAddons_record (gf : s.ledgerBase.gf = none) (cl : s.ledgerBase.cl = none) :
    (shapeAddons admitted binary m p).record = none :=
  productSlot_none gf cl (gf_enabled admitted) (cl_enabled admitted)

end Value

section Listed

variable (parts : LedgerInputParts) (admitted : s.HeaderAdmitted mirrors)
  (keccak : familyOccupied s .keccak = false) (bigint : familyOccupied s .bigint = false)
  {I σ : Type} (base : BinaryView B) (table : B.Data → ℕ × ℕ → Bool)
  (listed : (s.ledgerBase.gf.or s.ledgerBase.cl).isSome)
  (binary : BinaryHost (recordSlotView base table admitted listed)
    ((recordSlotView base table admitted listed).recordDrawCount
      (recordSlotDigits base table admitted listed) writes) outerSpec joinSpec spec)
  (m : MTableMember B (BytecodeStatement binary) s.ledgerBase.reserved)
  (p : SecondProductMember B (BytecodeStatement binary) s.ledgerBase.gf s.ledgerBase.cl)
  (tables : B.Data → Tables s.crossingGeometry)
  (input : BytecodeStatement binary → Input s.crossingGeometry)
  (bytecode : 0 < s.logKBytecode)
  (native : BytecodeStatement binary →
    Hosted.NativePart B (bytecodeNativeShape (s.ledgerShape (s.ledgerInputs parts)) bytecode))
  (nativeTargets : BytecodeStatement binary → Fin 1 → F128)
  (stmtOf : I → σ → BytecodeStatement binary)
  (merge : σ → ScheduledPortBatchOutput (shapeAddons admitted binary m p)
    (crossingContracts s.crossingGeometry tables input)
    ((shapePortFamilies s parts).map Prod.fst) s.ledgerBase.committed
    (shape := bytecodeNativeShape (s.ledgerShape (s.ledgerInputs parts)) bytecode) → σ)

/-- **The port batch of an admitted shape with no Keccak and no Xbigint and a listed binary
product**, with both laws proved and no premise on its dimensions.

The binary view is the view of the product in the record slot (`recordSlotView`): its record
dimension and pointer come from the shape's placement and entries, so they are the ledger
product's (`recordSlotView_dimensions`). The parameters are what no definition of the shape
fixes, and each is a Rust verifier input.
* `base`, `table`: the trace sources, and the committed Boolean table that holds the records and
  the pointer (`crates/binary-jolt-verifier/src/stages/link/binary.rs::shapes`).
* `outerSpec`, `joinSpec`, `spec`, `writes`, `binary`: the binary segment that hands the batch
  its statement, over that view and pointer.
* `m`: the M record check of a reserved table, `cycles.integer`
  (`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:193`).
  `ReservedBridge.tableMember` builds it from a bridge registered on the shape's M reservation.
* `p`: the CL product's record check when both products are listed, one of `products`
  (`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:194`).
* `tables`, `input`: the crossing families' committed rows and the points and weights handed to
  their contracts, the port families `held`
  (`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:196`,
  `crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::FamilyInput`).
* `bytecode`: the program table has at least two rows.
* `native`, `nativeTargets`: the bytecode batch's own claim and its target
  (`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::Bytecode::new`).
* `stmtOf`, `merge`: the batch's statement from the earlier stages' value, and the value passed
  on after it (`stages/reduce/ports/batch/pipeline.rs::prepare_ports_stream`). -/
def shapePortBatch : FullPortBatch (s.ledgerShape (s.ledgerInputs parts)) I B σ :=
  shapePortBatchAt parts admitted keccak bigint binary
    (recordSlotView_dimensions base table admitted listed) m p tables input bytecode native
    nativeTargets stmtOf merge

include keccak bigint native nativeTargets stmtOf merge in
/-- **The scheduled port batch of an admitted shape with no Keccak and no Xbigint and a listed
binary product is exactly priced** by the rows of the port parameters and the batch, for both
kinds of program. Its only premises are those of the value: no law and no dimension is assumed.
-/
theorem shapePortBatch_exactlyPricedBy :
    ExactlyPricedBy (FullShape.stageRows (s.ledgerShape (s.ledgerInputs parts)) .portParameters ++
        FullShape.stageRows (s.ledgerShape (s.ledgerInputs parts)) .memoryBytecode)
      (Schedule.scheduledPortBatchSpec (shapeAddons admitted binary m p)
        (crossingContracts s.crossingGeometry tables input)
        ((shapePortFamilies s parts).map Prod.fst) s.ledgerBase.committed
        (shape := bytecodeNativeShape (s.ledgerShape (s.ledgerInputs parts)) bytecode)) :=
  (shapePortBatch parts admitted keccak bigint base table listed binary m p tables input bytecode
    native nativeTargets stmtOf merge).scheduledPortBatch_exactlyPricedBy

end Listed

section None

open Schedule (noRecordView noRecordDigits noRecordHost noRecordStatement)

variable (parts : LedgerInputParts) (admitted : s.HeaderAdmitted mirrors)
  (keccak : familyOccupied s .keccak = false) (bigint : familyOccupied s .bigint = false)
  {I σ S : Type} (gf : s.ledgerBase.gf = none) (cl : s.ledgerBase.cl = none)
  (m : MTableMember B (BytecodeStatement (noRecordHost B S)) s.ledgerBase.reserved)
  (p : SecondProductMember B (BytecodeStatement (noRecordHost B S)) s.ledgerBase.gf
    s.ledgerBase.cl)
  (tables : B.Data → Tables s.crossingGeometry)
  (input : BytecodeStatement (noRecordHost B S) → Input s.crossingGeometry)
  (bytecode : 0 < s.logKBytecode)
  (native : BytecodeStatement (noRecordHost B S) →
    Hosted.NativePart B (bytecodeNativeShape (s.ledgerShape (s.ledgerInputs parts)) bytecode))
  (nativeTargets : BytecodeStatement (noRecordHost B S) → Fin 1 → F128)
  (stmtOf : I → σ → S)
  (merge : σ → ScheduledPortBatchOutput (shapeAddons admitted (noRecordHost B S) m p)
    (crossingContracts s.crossingGeometry tables input)
    ((shapePortFamilies s parts).map Prod.fst) s.ledgerBase.committed
    (shape := bytecodeNativeShape (s.ledgerShape (s.ledgerInputs parts)) bytecode) → σ)

/-- **The port batch of an admitted shape with no Keccak, no Xbigint and no binary product**,
with both laws proved. The record slot is empty, so the batch takes no binary parameter: its
binary fields are those of a batch with no record member (`FullPortBatch.noRecord`), and the
earlier stages hand it a value of `S` (`stmtOf`). The other parameters are those of
`shapePortBatch`. -/
def shapePortBatchOfNone : FullPortBatch (s.ledgerShape (s.ledgerInputs parts)) I B σ :=
  shapePortBatchAt parts admitted keccak bigint (noRecordHost B S)
    (fun _ listed => by rw [gf, cl] at listed; exact absurd listed (Option.not_mem_none _)) m p
    tables input bytecode native nativeTargets (fun i value => noRecordStatement (stmtOf i value))
    merge

include gf cl in
/-- **The scheduled port batch of an admitted shape with no Keccak, no Xbigint and no binary
product is exactly priced** by the rows of the port parameters and the batch, with the wire
written over the add-ons' own shapes, for both kinds of program. -/
theorem shapePortBatch_exactlyPricedBy_of_none :
    ExactlyPricedBy (FullShape.stageRows (s.ledgerShape (s.ledgerInputs parts)) .portParameters ++
        FullShape.stageRows (s.ledgerShape (s.ledgerInputs parts)) .memoryBytecode)
      (noRecordPortBatchSpec (shapePortBatchOfNone parts admitted keccak bigint gf cl m p tables
        input bytecode native nativeTargets stmtOf merge).toStage) :=
  (shapePortBatchOfNone parts admitted keccak bigint gf cl m p tables input bytecode native
    nativeTargets stmtOf merge).scheduledPortBatch_exactlyPricedBy_of_none
    (shapeAddons_record admitted (noRecordHost B S) m p gf cl)

end None

end BinaryJoltQed.Piop.Composition.Full
