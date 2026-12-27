import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.ShapeAddons
import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.LedgerBase

/-!
# The binary view of a shape's record slot

The record slot of the add-on claims holds the GF product when the header lists GF records, and
the CL product otherwise. This file builds the binary view of that product from the shape alone:
the placed family of the product on the shape's placement and record entries, and its committed
pointer (`recordSlotView`, `recordSlotDigits`). The view and the pointer have the dimensions of
the ledger product with no premise beyond admission (`recordSlotView_dimensions`).

A listed product has its rectangles on an admitted placement (`binaryRectsOf_isSome_of_admitted`):
admission checks that the placement's retained rectangles have the sizes of the retained
segments, and the product's segments are a run of them.
`crates/binary-jolt-verifier/src/stages/link/binary/descriptor.rs::RetainedShape::new`

## Main definitions

* `recordSlotGf`: the GF flag of the product in the record slot.
* `recordSlotFamily`, `recordSlotView`, `recordSlotDigits`: its placed family, view and pointer.

## Main results

* `binaryRectsOf_isSome_of_admitted`: a binary family with a positive capacity is placed.
* `recordSlotView_dimensions`: the view and pointer have the ledger product's dimensions.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive
open _root_.BinaryJoltQed.Full.Epoch1 (PlacementAdmitted binaryRectsOf familyCapacity binaryKind
  binaryFamilies binarySegments BinaryFamily keccakSegmentsOn retainedSegmentsOf
  retainedSegmentsOn)
open Binary (BinaryView DigitPointer PlacedBinaryFamily)
open Schedule (familyOccupied)
open Spec.Full.Epoch1 (Shape)
open Ledger.Epoch1 (ProductShape)

/-! ### A listed product is placed -/

/-- The family `gf` with a positive capacity is the one that `binaryRectsOf` looks up, and its
segments are all the segments of its flag. -/
private theorem binaryLookup {entries : _root_.BinaryJoltQed.Full.Epoch1.RecordEntries}
    {gf : Bool} (aux : ℕ) (pos : familyCapacity entries (binaryKind gf) ≠ 0) :
    (binaryFamilies entries).find? (·.gf == gf) =
        some ⟨gf, familyCapacity entries (binaryKind gf)⟩ ∧
      binarySegments entries aux gf =
        BinaryFamily.segments ⟨gf, familyCapacity entries (binaryKind gf)⟩ aux := by
  cases gf <;>
  · by_cases other : familyCapacity entries (binaryKind true) = 0 <;>
    by_cases mine : familyCapacity entries (binaryKind false) = 0 <;>
    simp_all [binaryFamilies, binarySegments, binaryKind]

/-- **A binary family with a positive capacity is placed** on an admitted placement: the family
is present, and the placement has its run of rectangles. Admission checks that the retained
rectangles have the sizes of the retained segments, GF, Keccak, CL and the crossing families in
that order, so the run of each family is complete.
`crates/binary-jolt-verifier/src/stages/link/binary/descriptor.rs::RetainedShape::new` -/
theorem binaryRectsOf_isSome_of_admitted {mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors}
    {logT logKRam logKBytecode : ℕ} {entries : _root_.BinaryJoltQed.Full.Epoch1.RecordEntries}
    {placement : _root_.BinaryJoltQed.Full.Placement} {gf : Bool}
    (admitted : PlacementAdmitted mirrors logT logKRam logKBytecode entries placement)
    (pos : familyCapacity entries (binaryKind gf) ≠ 0) :
    (binaryRectsOf placement logT logKRam logKBytecode entries gf).isSome := by
  have rects := admitted.rects
  unfold retainedSegmentsOf retainedSegmentsOn at rects
  cases keccak : keccakSegmentsOn logT (placement.native.widths logKBytecode logKRam) entries with
  | none => simp [keccak] at rects
  | some segments =>
    simp only [keccak, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at rects
    have length := congrArg List.length rects
    simp only [List.length_append, List.length_map] at length
    obtain ⟨find, mine⟩ :=
      binaryLookup (_root_.BinaryJoltQed.Full.Epoch1.binaryAux placement logT) pos
    unfold binaryRectsOf
    cases gf <;>
    · simp only [find, mine] at length ⊢
      simp [_root_.BinaryJoltQed.Full.Placement.widths, keccak]
      simp (disch := omega) only [guard, ite_eq_left, Option.pure_def, Option.bind_some,
        Option.isSome_some]

/-! ### The record slot of a shape -/

variable {B : OracleBundle} {s : Shape} {mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors}

/-- **The GF flag of the product in the record slot**: GF when the header lists GF records, else
CL, as `productSlot` fills the slot.
`crates/binary-jolt-verifier/src/stages/link/binary.rs::shapes` -/
abbrev recordSlotGf (s : Shape) : Bool := familyOccupied s .gfMultiply

/-- The product in the record slot is the listed product of the slot's family. -/
theorem recordSlot_listed {g : ProductShape} (hg : g ∈ s.ledgerBase.gf.or s.ledgerBase.cl) :
    s.product (binaryKind (recordSlotGf s)) = some g := by
  change (s.product .gfMultiply).or (s.product .carrylessMultiply) = some g at hg
  cases occupied : familyOccupied s .gfMultiply
  · simpa [Spec.Full.Epoch1.Shape.product, occupied, binaryKind] using hg
  · simpa [Spec.Full.Epoch1.Shape.product, occupied, binaryKind] using hg

/-- **The product in the record slot is placed** on the shape's admitted placement. -/
theorem recordSlot_present (admitted : s.HeaderAdmitted mirrors)
    (listed : (s.ledgerBase.gf.or s.ledgerBase.cl).isSome) :
    (binaryRectsOf s.placement s.logT s.logKRam.toNat s.logKBytecode s.records
      (recordSlotGf s)).isSome := by
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp listed
  have product := recordSlot_listed hg
  unfold Spec.Full.Epoch1.Shape.product at product
  split at product
  · next occupied =>
    refine binaryRectsOf_isSome_of_admitted admitted.placementValid (Nat.pos_iff_ne_zero.mp ?_)
    exact (Spec.Full.Epoch1.familyCapacity_pos_iff
      (Spec.Full.Epoch1.capacity_pos_of_valid admitted.records.1) _).mpr occupied
  · cases product

/-- **The placed family of the record slot**: the product's family on the shape's admitted
placement and record entries, with the digit count of the placement's binary pointer.
`table` is the committed Boolean table.
`crates/binary-jolt-verifier/src/stages/link/binary/descriptor.rs::RetainedShape::place` -/
def recordSlotFamily (table : B.Data → ℕ × ℕ → Bool) (admitted : s.HeaderAdmitted mirrors)
    (listed : (s.ledgerBase.gf.or s.ledgerBase.cl).isSome) :
    PlacedBinaryFamily B table s.logT (recordSlotGf s) :=
  PlacedBinaryFamily.ofAdmitted admitted.records.1 admitted.placementValid
    (recordSlot_present admitted listed)

/-- **The binary view of the record slot**: the view of the slot's placed family at the shape's
trace exponent, with the cycles that its committed pointer decodes. `base` gives the trace
sources and the cycle of a record where the digits do not decode. Every other field comes from
the shape.
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::rounds`,
`stages/link/binary/descriptor.rs::RetainedShape::with_precomputed` -/
def recordSlotView (base : BinaryView B) (table : B.Data → ℕ × ℕ → Bool)
    (admitted : s.HeaderAdmitted mirrors) (listed : (s.ledgerBase.gf.or s.ledgerBase.cl).isSome) :
    BinaryView B :=
  ({ base with logT := s.logT }.onPlacedFamily (recordSlotFamily table admitted listed)).decodedBy
    (recordSlotFamily table admitted listed).pointer.toDigitPointer

/-- **The committed pointer of the record slot**: the placed family's pointer. -/
def recordSlotDigits (base : BinaryView B) (table : B.Data → ℕ × ℕ → Bool)
    (admitted : s.HeaderAdmitted mirrors) (listed : (s.ledgerBase.gf.or s.ledgerBase.cl).isSome) :
    DigitPointer B (recordSlotView base table admitted listed).logT :=
  (recordSlotFamily table admitted listed).pointer.toDigitPointer

/-- **The view and pointer of the record slot have the dimensions of its product**: the record
dimension is the bit width of the family capacity minus one, and the pointer has the digits of
the placement's binary pointer. Admission is the only premise. -/
theorem recordSlotView_dimensions (base : BinaryView B) (table : B.Data → ℕ × ℕ → Bool)
    (admitted : s.HeaderAdmitted mirrors) (listed : (s.ledgerBase.gf.or s.ledgerBase.cl).isSome) :
    ∀ g ∈ s.ledgerBase.gf.or s.ledgerBase.cl,
      (recordSlotView base table admitted listed).logRecords = g.recordBits ∧
        (recordSlotDigits base table admitted listed).layout.digitCount = g.digits :=
  fun _ hg => onPlacedFamily_dimensions { base with logT := s.logT }
    (recordSlotFamily table admitted listed) rfl rfl (recordSlot_listed hg)

end BinaryJoltQed.Piop.Composition.Full
