import BinaryJoltQed.Piop.Integer.Proofs.Bigint.RecordBits
import BinaryJoltQed.Piop.Integer.Records.Proofs.Layout

/-!
# The honest bit vector of a class layout

The integer front reads one logical bit vector for all record slots. Each slot holds one record
of its class. Its logical bits sit at the slot's bit positions, and every other bit is zero. This file
defines that vector for any class layout, with M and Xbigint slots side by side. The M bit
vector `MLayout.logicalVector` is its instance at an M layout.

Rust writes the slots block by block. A block's slots take the class's live records in order,
then padding records. Each rectangle of a block copies one column range of every slot's logical
bits. The records of each slot are an input here: `records slot cls` is the record that the
honest prover writes in slot `slot` if its class is `cls`.

## Main definitions

* `CatalogueClass.Record`, `CatalogueClass.recordBit`: the record of a class and its logical bits.
* `ClassLayout.slotBit`, `ClassLayout.logicalVector`: the honest bit vector of a class layout.
* `Records.MLayout.classRecords`: the records of an M layout's slots.
* `ClassLayout.PlacesBitsApart`: every logical bit has its own position.

## Main statements

* `Records.MLayout.toClassLayout_logicalVector`: the M bit vector is the class layout's vector.
* `ClassLayout.projectBit_logicalVector`: the vector holds each record at its slot's positions.
* `ClassLayout.equationsHoldOn_logicalVector_encode`, `_dummy`: a slot holding an encoded or a
  padding Xbigint record satisfies its class equations on the honest vector.
* `Records.MLayout.toClassLayout_placesBitsApart`: an admitted M layout places bits apart.

## Where the layout and the records are proved

This file takes the layout and the records of each slot as inputs. `planLayout` models Rust's
Xbigint layout, and `planLayout_placesBitsApart` proves `PlacesBitsApart` for it. `planRecords`
models which record Rust puts in which slot. `packedVector_eq_logicalVector` proves that Rust
writes this vector when the records satisfy `RecordsFitWidth`: no record has a set bit past its
class's width.

Rust does not commit this vector as one table. It cuts each Xbigint rectangle at the class's
logical width and splits it into chunks that start every 64 bits, and gives each chunk one
source. Every chunk has 64 bits except possibly the last, which can have one bit: a 1281-bit
class ends in a one-bit chunk. Rust rejects any other width. A chunk below the record's memory
bits reads native memory before or after the call and must have 64 bits. A chunk at or above
them reads advice. So one rectangle can mix the three sources. No statement in this file reads
the chunks.
`crates/binary-jolt-verifier/src/bitz/leaves/compile.rs:130` (`BigintChunk::for_rectangle`)
-/

namespace BinaryJoltQed.Piop.Integer

open Records (MOpcode MLayout MRecord)
open Ext.Bigint (Call)

namespace CatalogueClass

/-- **The record of a class**: an M record for an M class, and the five view values for an
Xbigint class.
`crates/binary-jolt-arith/src/integer/rv64m.rs::Record`,
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintRecord` -/
def Record : CatalogueClass → Type
  | .m _ => MRecord
  | .bigint _ => Bigint.RecordValues

/-- **Logical bit `bit` of a record of the class.** These are the bits that Rust packs for the
record, before it places them in the logical vector.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::pack_outputs`,
`crates/binary-jolt-arith/src/integer/bigint.rs::place` -/
def recordBit : (cls : CatalogueClass) → cls.Record → ℕ → Bool
  | .m op, record, bit => MRecord.logicalBit op record bit
  | .bigint call, record, bit => Bigint.logicalBit call record bit

end CatalogueClass

namespace ClassLayout

variable (layout : ClassLayout)

/-- **Logical bit `bit` of the record in slot `slot`.** The record is `records slot cls` for
the slot's class `cls`. An unused slot has no record, and all its bits are false. -/
def slotBit (records : (slot : ℕ) → (cls : CatalogueClass) → cls.Record) (slot bit : ℕ) :
    Bool :=
  match layout.slotClass slot with
  | none => false
  | some cls => cls.recordBit (records slot cls) bit

open Classical in
/-- **The honest bit vector of a class layout.** A position is set exactly when it holds a set
logical bit of some slot's record. Every other position is zero.

Read the Lean as follows. Position `position` is true when some slot below $2^m$ has a logical
bit `bit` placed at `position`, and that bit of its record is true.

Rust starts from a zero vector and copies each slot's logical bits to their positions. The two
agree when no two bits share a position, which is `PlacesBitsApart`.
`crates/binary-jolt-prover/src/bitz/witness/packed.rs:400-461` (`PackedLogical::new_bigint`) -/
noncomputable def logicalVector (records : (slot : ℕ) → (cls : CatalogueClass) → cls.Record) :
    Fin (2 ^ layout.logBits) → Bool :=
  fun position => decide (∃ slot < 2 ^ layout.logSlots, ∃ bit,
    layout.bitPosition slot bit = some position.val ∧ layout.slotBit records slot bit = true)

end ClassLayout

namespace Records.MLayout

variable (layout : MLayout)

/-- **The records of an M layout's slots.** A slot of opcode `op` and local index `index`
holds the live record below the opcode's count, and the padding record past it. Only the slot's own
class is read. Another M class gets its record at the slot's index, and an Xbigint class gets
its padding record. -/
def classRecords (live : MOpcode → ℕ → MRecord) :
    (slot : ℕ) → (cls : CatalogueClass) → cls.Record
  | slot, .m op =>
      match layout.slotRecord slot with
      | some (_, index) => recordAt layout.counts live op index
      | none => dummyRecord op
  | _, .bigint call => Bigint.dummyRecord call

/-- The class layout of an M layout reads each slot's bits from the slot's M record. -/
theorem toClassLayout_slotBit (live : MOpcode → ℕ → MRecord) :
    layout.toClassLayout.slotBit (layout.classRecords live) = layout.slotBit live := by
  funext slot bit
  cases hs : layout.slotRecord slot with
  | none => simp [ClassLayout.slotBit, MLayout.slotBit, MLayout.toClassLayout, hs]
  | some pair =>
    obtain ⟨op, index⟩ := pair
    simp [ClassLayout.slotBit, MLayout.slotBit, MLayout.toClassLayout, hs, classRecords,
      CatalogueClass.recordBit]

/-- **The M bit vector is the honest bit vector of its class layout.** So the class-layout
vector generalizes `MLayout.logicalVector` and does not replace it. -/
theorem toClassLayout_logicalVector (live : MOpcode → ℕ → MRecord) :
    layout.toClassLayout.logicalVector (layout.classRecords live) = layout.logicalVector live := by
  funext position
  apply Bool.eq_iff_iff.mpr
  simp only [ClassLayout.logicalVector, MLayout.logicalVector, decide_eq_true_eq,
    toClassLayout_slotBit]
  exact Iff.rfl

end Records.MLayout

namespace ClassLayout

variable (layout : ClassLayout)

/-- **The layout places logical bits apart.** Every logical bit of a used slot has a position in
the bit vector, and no two bits share a position. Then the honest bit vector holds each record's
logical bits at its slot's positions.

* `positioned`: a used slot below $2^m$ places each logical bit of its class below $2^n$.
* `apart`: two slots below $2^m$ never place two different bits at one position.

Rust checks that each rectangle is the one computed from the slot spans. Those rectangles do
not overlap. An admitted M layout has both properties (`MLayout.toClassLayout_placesBitsApart`).
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs:515-546` (`IntegerLayout::check_rectangles`) -/
structure PlacesBitsApart : Prop where
  /-- Each logical bit of a used slot has a position in the bit vector. -/
  positioned : ∀ {slot : ℕ} {cls : CatalogueClass}, slot < 2 ^ layout.logSlots →
    layout.slotClass slot = some cls → ∀ bit < cls.logicalBits,
      ∃ position < 2 ^ layout.logBits, layout.bitPosition slot bit = some position
  /-- No two bits of slots below $2^m$ share a position. -/
  apart : ∀ {slot slot' bit bit' position : ℕ}, slot < 2 ^ layout.logSlots →
    slot' < 2 ^ layout.logSlots → layout.bitPosition slot bit = some position →
    layout.bitPosition slot' bit' = some position → slot = slot' ∧ bit = bit'

variable {layout}

/-- **The honest bit vector holds each record at its slot's positions.** Read logical bit `bit`
of a used slot from the honest bit vector. The result is that bit of the slot's record.

The premise `hplace` gives the bit a position and keeps other bits off it. The premise `hbit`
keeps the bit among the class's logical bits, which are the bits with a position.
`crates/binary-jolt-prover/src/bitz/witness/packed.rs:400-461` (`PackedLogical::new_bigint`) -/
theorem projectBit_logicalVector (hplace : layout.PlacesBitsApart)
    (records : (slot : ℕ) → (cls : CatalogueClass) → cls.Record) {slot : ℕ}
    (hs : slot < 2 ^ layout.logSlots) {cls : CatalogueClass} (hc : layout.slotClass slot = some cls)
    {bit : ℕ} (hbit : bit < cls.logicalBits) :
    layout.projectBit (layout.logicalVector records) slot bit =
      cls.recordBit (records slot cls) bit := by
  classical
  obtain ⟨p, hp, pos⟩ := hplace.positioned hs hc bit hbit
  simp only [projectBit, pos, dite_eq_left hp, logicalVector]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨slot', hs', bit', pos', set⟩
    obtain ⟨rfl, rfl⟩ := hplace.apart hs hs' pos pos'
    simpa [slotBit, hc] using set
  · exact fun set => ⟨slot, hs, bit, pos, by simpa [slotBit, hc] using set⟩

/-- **A slot that holds an encoded Xbigint record satisfies its class equations.** This is
`equationsHoldOn_projectBit_encode` on the honest bit vector, with no premise on the bits.

The premise `hplace` replaces the placement premise there. The premise `h` says the slot's
record comes from Rust's encoder.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::encode` -/
theorem equationsHoldOn_logicalVector_encode (hplace : layout.PlacesBitsApart)
    (records : (slot : ℕ) → (cls : CatalogueClass) → cls.Record) {slot : ℕ}
    (hs : slot < 2 ^ layout.logSlots) {call : Call}
    (hc : layout.slotClass slot = some (.bigint call)) {a b : ℕ}
    (h : Bigint.encode call a b = some (records slot (.bigint call))) :
    (CatalogueClass.bigint call).EquationsHoldOn ((CatalogueClass.bigint call).decodedViews
      (layout.projectBit (layout.logicalVector records) slot)) :=
  layout.equationsHoldOn_projectBit_encode _ slot call h fun _ hi =>
    projectBit_logicalVector hplace records hs hc hi

/-- **A slot that holds a padding Xbigint record satisfies its class equations.** This is
`equationsHoldOn_projectBit_dummy` on the honest bit vector, with no premise on the bits.

The premise `hplace` replaces the placement premise there. The premise `hdummy` says the slot
holds the padding record.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::dummy` -/
theorem equationsHoldOn_logicalVector_dummy (hplace : layout.PlacesBitsApart)
    (records : (slot : ℕ) → (cls : CatalogueClass) → cls.Record) {slot : ℕ}
    (hs : slot < 2 ^ layout.logSlots) {call : Call}
    (hc : layout.slotClass slot = some (.bigint call))
    (hdummy : records slot (.bigint call) = Bigint.dummyRecord call) :
    (CatalogueClass.bigint call).EquationsHoldOn ((CatalogueClass.bigint call).decodedViews
      (layout.projectBit (layout.logicalVector records) slot)) :=
  layout.equationsHoldOn_projectBit_dummy _ slot call fun _ hi =>
    (projectBit_logicalVector hplace records hs hc hi).trans (by rw [hdummy]; rfl)

end ClassLayout

/-- **An admitted M layout places logical bits apart.** So `ClassLayout.PlacesBitsApart` holds
for every M layout that Rust admits.
`crates/binary-jolt-verifier/src/bitz/piop/weight/mod.rs::coefficient_at` -/
theorem Records.MLayout.toClassLayout_placesBitsApart {layout : MLayout} (ha : layout.Admitted) :
    layout.toClassLayout.PlacesBitsApart where
  positioned {slot cls} hs hc bit hbit := by
    cases hrec : layout.slotRecord slot with
    | none => simp [MLayout.toClassLayout, hrec] at hc
    | some pair =>
      obtain ⟨op, index⟩ := pair
      simp only [MLayout.toClassLayout, hrec, Option.map_some, Option.some.injEq] at hc
      subst hc
      exact Records.LayoutProof.position_exists ha.placed hs hrec hbit
  apart _ _ h h' := Records.LayoutProof.position_injective ha.placed h h'

end BinaryJoltQed.Piop.Integer
