import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.ContractsBatch
import BinaryJoltQed.Piop.Binary.Proofs.ClassTiles
import BinaryJoltQed.Piop.Binary.Proofs.TiledView
import BinaryJoltQed.Piop.Binary.Proofs.HostSteps
import BinaryJoltQed.Spec.Full.Epoch1.Admission
import BinaryJoltQed.Spec.Full.Proofs.Registration
import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.Link.Early

/-!
# The add-on claims of a shape

The add-ons that host claims before the ports are M, the binary products and Xkeccak. This file
builds their claims from one part per add-on and the record slot that the shape's products give
(`addonParts`, `productSlot`). The Xkeccak part hosts the early members of the Keccak partitions
(`XkeccakPart`). At a shape with no Keccak and no Xbigint records it proves the add-on law in
every case of the products (`addonMembersOf_products`).

The parts must be empty for a disabled add-on. Admission gives this: the header reader admits a
record type only when the configuration enables its family, so a listed product is enabled
(`enabled_of_product`). The placement reserves an M table only for a positive M capacity, so a
reserved M table has M enabled (`m_enabled_of_reserved`).
`crates/binary-jolt-verifier/src/proof/execution_header.rs:112` (the family filter of
`read_checked`), `crates/binary-jolt-arith/src/configuration.rs::Configuration::families`

The record member's dimensions are those of the binary view and its pointer. For the view of a
placed binary family they are the ledger product's (`onPlacedFamily_dimensions`).

## Main definitions

* `SecondProductMember`: the CL product's own record member when both products are listed.
* `XkeccakPart`, `XkeccakPart.gate`: the early members of the Keccak partitions at each
  statement, with fixed shapes, and the part that is empty when Xkeccak is off.
* `addonParts`, `productSlot`: the add-on parts and the record slot of a shape.

## Main results

* `enabled_of_product`, `m_enabled_of_reserved`: listed products and a reserved M table are
  enabled.
* `addonParts_off`, `XkeccakPart.gate_off`: a disabled add-on's part hosts no claim.
* `addonMembersOf_products`: the add-on claims host the shape's members.
* `onPlacedFamily_dimensions`: a placed family's view has the ledger product's dimensions.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Verifier.Transcript
open Ledger.Full (FullShape)
open Ledger.Epoch1 (ProductShape)
open Binary (BinaryView DigitPointer BinaryHost PlacedBinaryFamily)
open Schedule (Addon AddonClaims BytecodeStatement RecordSlot familyOccupied)
open Spec.Full.Epoch1 (Shape)
open Hosted (MemberShape)
open Reduce.Ports (claimShapes)
open Reduce.Ports.Ported (EarlyPartition earlyClaims)

variable {O : OracleBundle} {S : Type}

/-! ### Admission enables the listed add-ons -/

/-- **A listed binary product is enabled**: the header lists records of its family, and the
header reader admits only records of enabled families.
`crates/binary-jolt-verifier/src/proof/execution_header.rs:112` (`read_checked`) -/
theorem enabled_of_product {s : Shape} (enabled : s.records.enabled s.configuration = true)
    {k : _root_.BinaryJoltQed.Full.FamilyKind} (listed : (s.product k).isSome) :
    k.enabled s.configuration = true := by
  have occupied : familyOccupied s k = true := by
    unfold Shape.product at listed
    split at listed
    · assumption
    · cases listed
  cases on : k.enabled s.configuration
  · rw [Schedule.occupied_eq_false enabled on] at occupied
    exact occupied
  · rfl

/-- A record type of positive capacity has an entry in the header. -/
theorem exists_mem_of_capacityOf {entries : _root_.BinaryJoltQed.Full.Epoch1.RecordEntries}
    {type : _root_.BinaryJoltQed.Full.Epoch1.RecordType} (pos : entries.capacityOf type ≠ 0) :
    ∃ entry ∈ entries, entry.type = type := by
  unfold _root_.BinaryJoltQed.Full.Epoch1.RecordEntries.capacityOf
    _root_.BinaryJoltQed.Full.Epoch1.RecordEntries.get at pos
  cases found : entries.find? (·.type == type) with
  | none => rw [found] at pos; exact absurd rfl pos
  | some entry =>
    have same : (entry.type == type) = true := (List.find?_eq_some_iff_append.1 found).1
    exact ⟨entry, List.mem_of_find?_eq_some found, beq_iff_eq.1 same⟩

/-- **A reserved M table has M enabled.** The placement reserves an M table only when some M
capacity is positive. Then the header lists an M record, and the header reader admits it only
when M is enabled.
`crates/binary-jolt-arith/src/integer/placement.rs::RecordPlacement::capacities`,
`crates/binary-jolt-verifier/src/proof/execution_header.rs:112` (`read_checked`) -/
theorem m_enabled_of_reserved {mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors} {s : Shape}
    (admitted : s.HeaderAdmitted mirrors) (reserved : s.ledgerBase.reserved.isSome) :
    Addon.m.enabled s.configuration = true := by
  have integer : s.placement.integer.isSome := by
    cases h : s.placement.integer with
    | some _ => rfl
    | none =>
      have core : s.core.placement.integer = none := by
        simp only [Shape.core, Spec.Full.Epoch1.basePlacement, h, Option.map_none]
      cases m : s.configuration.m <;>
        simp only [Ledger.Epoch1.ReplayShape.reserved, Shape.ledgerBase, Shape.mTable, core, m,
          Bool.false_eq_true, ↓reduceIte, Option.isSome_none] at reserved
  obtain ⟨inWord, padded, chosen⟩ := admitted.placementValid.integer
  rw [chosen, _root_.BinaryJoltQed.Full.Epoch1.integerReservation] at integer
  have sum : ((List.finRange 13).map fun opcode =>
      s.records.capacityOf (.m opcode)).sum ≠ 0 := by
    intro zero
    simp only [zero, ↓reduceIte, Option.isSome_none, Bool.false_eq_true] at integer
  obtain ⟨opcode, -, pos⟩ : ∃ opcode ∈ List.finRange 13,
      s.records.capacityOf (.m opcode) ≠ 0 := by
    by_contra none
    exact sum (List.sum_eq_zero fun x mem => by
      obtain ⟨opcode, inRange, rfl⟩ := List.mem_map.1 mem
      exact Classical.byContradiction fun pos => none ⟨opcode, inRange, pos⟩)
  obtain ⟨entry, mem, type⟩ := exists_mem_of_capacityOf pos
  have on := List.all_eq_true.1 admitted.records.2 entry mem
  rw [type] at on
  exact on

/-! ### The parts of a shape -/

/-- **The CL product's own record member when both binary products are listed**, and nothing
otherwise. With both listed, the GF product holds the record slot and the CL product hosts its
own member.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (one host input per product) -/
def SecondProductMember (O : OracleBundle) (S : Type) :
    Option ProductShape → Option ProductShape → Type
  | some _, some c => ProductRecordMember O S c
  | _, _ => PUnit

/-- The CL add-on's part: the CL product's own record member when both products are listed. -/
def SecondProductMember.part : {gf cl : Option ProductShape} →
    SecondProductMember O S gf cl → AddonPart O S
  | some _, some _, p => ProductRecordMember.part p
  | none, _, _ => AddonPart.none
  | some _, none, _ => AddonPart.none

/-- **The Xkeccak add-on's part**: the early members of the Keccak partitions at each statement,
five per occupied partition in Rust's order (`earlyClaims`). Their shapes are fixed before any
draw.
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/members.rs::KeccakPortShape::members`,
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`
(the early members come first) -/
structure XkeccakPart (O : OracleBundle) (S : Type) where
  /-- The occupied Keccak partitions at each statement. -/
  partitions : S → List (EarlyPartition O)
  /-- The shapes of their early members. -/
  shapes : List MemberShape
  /-- The early members have the fixed shapes. -/
  claims_shapes : ∀ st, claimShapes (earlyClaims (partitions st)) = shapes

namespace XkeccakPart

/-- The part with no partition. -/
def empty : XkeccakPart O S := ⟨fun _ => [], [], fun _ => rfl⟩

/-- **The part when Xkeccak is `on`**, and the empty part otherwise. Rust has no Keccak record,
so no partition, when Xkeccak is off.
`crates/binary-jolt-verifier/src/proof/execution_header.rs:112` (the family filter of
`read_checked`) -/
def gate (on : Bool) (k : XkeccakPart O S) : XkeccakPart O S :=
  bif on then k else empty

/-- The gated part has no shape when Xkeccak is off. -/
theorem gate_off {cfg : Bytecode.Configuration} (k : XkeccakPart O S) :
    Addon.xkeccak.enabled cfg = false → (k.gate (Addon.xkeccak.enabled cfg)).shapes = [] :=
  fun off => by rw [off]; rfl

/-- The gated empty part has no shape. -/
theorem gate_empty (on : Bool) : ((empty : XkeccakPart O S).gate on).shapes = [] := by
  cases on <;> rfl

/-- The add-on part of the Xkeccak claims. -/
def part (k : XkeccakPart O S) : AddonPart O S :=
  ⟨k.shapes, fun st => earlyClaims (k.partitions st), k.claims_shapes⟩

end XkeccakPart

/-- **The add-on parts of a shape**: the M table's record member for M, the CL product's own
record member for Zbc, the Keccak partitions' early members for Xkeccak, and no claim for the
other add-ons. The record slot's product hosts its record member through the slot, not its part.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` (the hosts before the ports) -/
def addonParts {reserved : Option Ledger.BridgePlan} {gf cl : Option ProductShape}
    (m : MTableMember O S reserved) (p : SecondProductMember O S gf cl) (k : XkeccakPart O S) :
    Addon → AddonPart O S
  | .m => m.part
  | .zbc => p.part
  | .xkeccak => k.part
  | .zicclsm | .xgf128 | .xbigint => AddonPart.none

/-- **A disabled add-on's part hosts no claim**, when a reserved M table has M enabled, a listed
CL product has Zbc enabled, and the Xkeccak part has no shape with Xkeccak off. -/
theorem addonParts_off {cfg : Bytecode.Configuration} {reserved : Option Ledger.BridgePlan}
    {gf cl : Option ProductShape} (mOn : reserved.isSome → Addon.m.enabled cfg = true)
    (clOn : cl.isSome → Addon.zbc.enabled cfg = true) (m : MTableMember O S reserved)
    (p : SecondProductMember O S gf cl) {k : XkeccakPart O S}
    (kOff : Addon.xkeccak.enabled cfg = false → k.shapes = []) :
    ∀ a, a.enabled cfg = false → (addonParts m p k a).shapes = [] := by
  intro a off
  cases a with
  | m =>
    cases reserved with
    | none => rfl
    | some _ => exact absurd (mOn rfl) (by rw [off]; exact Bool.false_ne_true)
  | zbc =>
    cases gf with
    | none => rfl
    | some _ =>
      cases cl with
      | none => rfl
      | some _ => exact absurd (clOn rfl) (by rw [off]; exact Bool.false_ne_true)
  | xkeccak => exact kOff off
  | zicclsm | xgf128 | xbigint => rfl

/-- **The record slot of a shape's products**: the GF product's when it is listed, else the CL
product's, and none without a product.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::Shape` -/
def productSlot {cfg : Bytecode.Configuration} :
    (gf cl : Option ProductShape) → (gf.isSome → Addon.xgf128.enabled cfg = true) →
      (cl.isSome → Addon.zbc.enabled cfg = true) → Option (RecordSlot (O := O) cfg S)
  | some _, _, gfOn, _ => some (RecordSlot.alone .xgf128 (.inr rfl) (gfOn rfl))
  | none, some _, _, clOn => some (RecordSlot.alone .zbc (.inl rfl) (clOn rfl))
  | none, none, _, _ => none

/-- With neither product listed, there is no record slot. -/
theorem productSlot_none {cfg : Bytecode.Configuration} {gf cl : Option ProductShape}
    (hg : gf = none) (hc : cl = none) (gfOn : gf.isSome → Addon.xgf128.enabled cfg = true)
    (clOn : cl.isSome → Addon.zbc.enabled cfg = true) :
    productSlot (O := O) (S := S) gf cl gfOn clOn = none := by
  subst hg hc
  rfl

/-! ### The add-on law -/

section Law

variable {view : BinaryView O} {outerSpec joinSpec spec : OracleProtocolSpec}
  {digits : DigitPointer O view.logT} {writes : Bool} {cfg : Bytecode.Configuration}
  {host : BinaryHost view (view.recordDrawCount digits writes) outerSpec joinSpec spec}

/-- The cases of `addonMembersOf_products`, over the products as variables. -/
theorem addonMembersOf_productCases {full : FullShape} (keccak : full.keccak = none)
    (bigint : full.bigint = none) :
    ∀ {gf cl : Option ProductShape}, full.base.gf = gf → full.base.cl = cl →
      ∀ (gfOn : gf.isSome → Addon.xgf128.enabled cfg = true)
      (clOn : cl.isSome → Addon.zbc.enabled cfg = true)
      (m : MTableMember O (BytecodeStatement host) full.base.reserved)
      (p : SecondProductMember O (BytecodeStatement host) gf cl)
      (k : XkeccakPart O (BytecodeStatement host)), k.shapes = [] →
      ∀ (off : ∀ a, a.enabled cfg = false → (addonParts m p k a).shapes = []),
      (∀ g ∈ gf.or cl, view.logRecords = g.recordBits ∧
        digits.layout.digitCount = g.digits) →
      AddonMembersOf full
        (AddonClaims.ofParts (addonParts m p k) off (productSlot gf cl gfOn clOn))
  | none, none, hgf, hcl, _, _, m, _, _, hk, off, _ =>
    addonMembersOf_noProducts _ off keccak bigint hgf hcl hk rfl rfl rfl m rfl
  | some g, none, hgf, hcl, gfOn, _, m, _, _, hk, off, dims =>
    addonMembersOf_gfOnly _ off keccak bigint hgf hcl (gfOn rfl) (dims g rfl).1 (dims g rfl).2
      hk rfl rfl m rfl
  | none, some c, hgf, hcl, _, clOn, m, _, _, hk, off, dims =>
    addonMembersOf_clOnly _ off keccak bigint hgf hcl (clOn rfl) (dims c rfl).1 (dims c rfl).2
      hk rfl rfl m rfl
  | some g, some _, hgf, hcl, gfOn, _, m, p, _, hk, off, dims =>
    addonMembersOf_bothProducts _ off keccak bigint hgf hcl (gfOn rfl) (dims g rfl).1
      (dims g rfl).2 p rfl hk rfl m rfl

/-- **With no Keccak partition and no Xbigint class, the add-on claims of the shape's parts host
the shape's members**, in every case of the binary products. The premise `dims` says that the
binary view and its pointer have the dimensions of the product that holds the record slot, and
`noKeccak` that the Xkeccak part hosts no member. -/
theorem addonMembersOf_products {full : FullShape} (keccak : full.keccak = none)
    (bigint : full.bigint = none)
    (gfOn : full.base.gf.isSome → Addon.xgf128.enabled cfg = true)
    (clOn : full.base.cl.isSome → Addon.zbc.enabled cfg = true)
    (m : MTableMember O (BytecodeStatement host) full.base.reserved)
    (p : SecondProductMember O (BytecodeStatement host) full.base.gf full.base.cl)
    (k : XkeccakPart O (BytecodeStatement host)) (noKeccak : k.shapes = [])
    (off : ∀ a, a.enabled cfg = false → (addonParts m p k a).shapes = [])
    (dims : ∀ g ∈ full.base.gf.or full.base.cl, view.logRecords = g.recordBits ∧
      digits.layout.digitCount = g.digits) :
    AddonMembersOf full (AddonClaims.ofParts (addonParts m p k) off
      (productSlot full.base.gf full.base.cl gfOn clOn)) :=
  addonMembersOf_productCases keccak bigint rfl rfl gfOn clOn m p k noKeccak off dims

end Law

/-! ### The dimensions of a placed family's view -/

/-- **The view of a placed binary family has the ledger product's dimensions**: its record
dimension is the bit width of the family capacity minus one, and its pointer has the digits of
the placement's binary pointer. The family must sit on the shape's placement and entries.
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::rounds`,
`stages/link/binary/descriptor.rs::RetainedShape::with_precomputed` -/
theorem onPlacedFamily_dimensions {table : O.Data → ℕ × ℕ → Bool} {gf : Bool} {s : Shape}
    (base : BinaryView O) (family : PlacedBinaryFamily O table base.logT gf)
    (placement : family.placement = s.placement) (entries : family.entries = s.records)
    {g : ProductShape}
    (listed : s.product (_root_.BinaryJoltQed.Full.Epoch1.binaryKind gf) = some g) :
    ((base.onPlacedFamily family).decodedBy family.pointer.toDigitPointer).logRecords =
        g.recordBits ∧
      family.pointer.toDigitPointer.layout.digitCount = g.digits := by
  unfold Shape.product at listed
  split at listed
  · cases listed
    refine ⟨?_, ?_⟩
    · change _root_.BinaryJoltQed.Full.clog2 family.pointer.family.capacity = _
      rw [_root_.BinaryJoltQed.Full.Epoch1.capacity_of_binaryRectsOf family.binaryRectsOf_pointer,
        entries, _root_.BinaryJoltQed.Full.clog2, _root_.BinaryJoltQed.Full.bitWidth_eq_size]
    · change family.digits = s.placement.pointerDigits.getD 0
      rw [← placement, family.pointerDigits]
      rfl
  · cases listed

end BinaryJoltQed.Piop.Composition.Full
