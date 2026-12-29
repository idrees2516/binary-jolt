import BinaryJoltQed.Piop.Integer.Exponent.Defs.XbigintSources
import BinaryJoltQed.Piop.Integer.Proofs.Bigint.Layout.Unique
import BinaryJoltQed.Spec.Defs.PortIdFacts

/-!
# Rust's Xbigint leaf layout of a plan

The leaf compiler cuts each Xbigint record into chunks of its class's first span
(`crates/binary-jolt-verifier/src/bitz/leaves/compile/sizes.rs:65-84`, `original_sizes`): for each
rectangle of the span, `BigintChunk::for_rectangle` reads 64-bit words from the rectangle's first
bit, the last one clipped to the record's width
(`crates/binary-jolt-verifier/src/bitz/leaves/compile.rs:130-162`). A word below the RAM views
is a RAM word, read before the call below the output port and after it on the output port; any
other chunk is advice, of a whole word or of one scalar bit. `bigint_sizes` merges consecutive
chunks of one class into one piece (`crates/binary-jolt-verifier/src/bitz/leaves/compile.rs:77`).
The RAM gather of a native piece reads the side's word offsets
(`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::ram_offsets`).

This file builds that layout from the plan's class layout (`planLayout`) as an `XbigintLayout`
and the compiled pieces of its classes. It shows that the chunks do not depend on the widen mask:
they are the words of the record in bit order, the last one a scalar bit for `MULMOD`.

## Main definitions

* `XbigintChunk`, `XbigintChunk.ofBit`, `xbigintRectangleChunks`: Rust's chunks of a rectangle.
* `xbigintChunks`, `xbigintClasses`: the chunks of a class's first span and its classes.
* `xbigintRamOffsets`: the word offsets of a RAM side.
* `planRankSlot`, `planXbigintPosition`: the slot of a class rank and the place of a record bit.
* `planXbigintLayout`: Rust's Xbigint layout of the plan, on a logical vector of any size.
* `XbigintLayout.compiledPiece`: a class's piece with the weights that the compiler builds.

## Main statements

* `xbigintChunks_eq`: the chunks of the first span are those of the whole record.
* `planChunkOffsets_eq`: the compiled native weights sit at the side's RAM offsets.
* `planXbigintLayout_binds`: every class's compiled piece binds it (`XbigintLayout.Binds`).
-/

namespace BinaryJoltQed.Piop.Integer

open Ext.Bigint (Call)
open Records (dyadicRanges isPowerOfTwo)
open BF128Ghash

/-- **One chunk of an Xbigint record**: the RAM word at word offset `offset` of a side, or an
advice chunk from `firstBit`.
`crates/binary-jolt-verifier/src/bitz/leaves/compile.rs:123-127` (`BigintChunk`) -/
inductive XbigintChunk
  /-- A RAM word. -/
  | ram (side : XbigintRamSide) (offset : ℕ)
  /-- An advice chunk. -/
  | advice (firstBit : ℕ) (bits : XbigintTableBits)
  deriving DecidableEq

/-- The logical bits of an Xbigint record that its RAM ports hold: 256 per port.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::ram_bits` -/
def xbigintRamBits (call : Call) : ℕ := (Bigint.portKinds call).length * Bigint.portWidth

/-- **The chunk from bit `first` of a rectangle that ends at `stop`**, or nothing where Rust
reports `LeavesError::Dimension`. The chunk reads $\min(\mathit{stop} - \mathit{first}, 64)$
bits, which must be one or 64, from a multiple of 64. A chunk at or past `ramBits` is advice. A
RAM chunk must be a whole word; it is on the pre side below the last port's 256 bits.
`crates/binary-jolt-verifier/src/bitz/leaves/compile.rs:130-162` (`BigintChunk::for_rectangle`) -/
def XbigintChunk.ofBit (ramBits stop first : ℕ) : Option XbigintChunk :=
  let bits? : Option XbigintTableBits :=
    if min (stop - first) 64 = 1 then some .scalar
    else if min (stop - first) 64 = 64 then some .word else none
  bits?.bind fun bits =>
    if first % 64 ≠ 0 then none
    else if ramBits ≤ first then some (.advice first bits)
    else if bits ≠ .word then none
    else some (.ram (if first < ramBits - Bigint.portWidth then .pre else .post) (first / 64))

/-- **The chunks from bit `first` to bit `stop`**, every 64 bits, or nothing if one is rejected.
`crates/binary-jolt-verifier/src/bitz/leaves/compile.rs:130-162` (`BigintChunk::for_rectangle`) -/
def xbigintChunksBetween (ramBits first stop : ℕ) : Option (List XbigintChunk) :=
  ((List.range ((stop - first + 63) / 64)).map fun k => first + 64 * k).mapM
    (XbigintChunk.ofBit ramBits stop)

/-- **The chunks of a rectangle** of $2^w$ columns from `firstBit`, clipped to the record's
logical bits.
`crates/binary-jolt-verifier/src/bitz/leaves/compile.rs:130-162` (`BigintChunk::for_rectangle`) -/
def xbigintRectangleChunks (call : Call) (firstBit logWidth : ℕ) : Option (List XbigintChunk) :=
  xbigintChunksBetween (xbigintRamBits call) firstBit
    (min (firstBit + 2 ^ logWidth) (Bigint.logicalBits call))

/-- **The chunks of a class's first span**, rectangle by rectangle. Every span of a class has
the same bit pieces (`ClassSpan.pieces` reads only the class), and the layout's rectangle order
lists one span's pieces in the order of `ClassSpan.pieces`, widest first
(`classPieces_filter_span`).
`crates/binary-jolt-verifier/src/bitz/leaves/compile/sizes.rs:65-84` (`original_sizes`) -/
def xbigintChunks (widenMask : ℕ) (call : Call) : Option (List XbigintChunk) :=
  (((⟨.bigint call, 0, 0, 0⟩ : ClassSpan).pieces widenMask).mapM fun piece =>
    xbigintRectangleChunks call piece.firstBit piece.logWidth).map List.flatten

/-- The leaf class of a chunk of the class with ordinal `ordinal`.
`crates/binary-jolt-verifier/src/bitz/leaves/compile.rs:165-174` (`BigintChunk::class`) -/
def XbigintChunk.leafClass (ordinal : ℕ) : XbigintChunk → XbigintLeafClass
  | .ram side _ => .native ordinal side
  | .advice firstBit bits => .advice ordinal firstBit bits

/-- **Consecutive chunks of one class make one piece**: a class is appended unless it is the last
one. `crates/binary-jolt-verifier/src/bitz/leaves/compile.rs:77-111` (`bigint_sizes`) -/
def mergeClassRuns (classes : List XbigintLeafClass) : List XbigintLeafClass :=
  classes.foldl (fun out cls => if out.getLast? = some cls then out else out ++ [cls]) []

/-- The class ordinal of an Xbigint call: its flavour index.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::ordinal` -/
def xbigintOrdinal (call : Call) : ℕ := (Ports.bigintFlavour call).val

/-- The Xbigint call of a class ordinal below ten. -/
def xbigintCallOf? (ordinal : ℕ) : Option Call :=
  if h : ordinal < 10 then some (Ports.bigintCall ⟨ordinal, h⟩) else none

/-- **The classes of an Xbigint call**, in split order. A rejected chunk leaves no class; this
does not happen (`xbigintChunks_eq`). -/
def xbigintClasses (widenMask : ℕ) (call : Call) : List XbigintLeafClass :=
  mergeClassRuns (((xbigintChunks widenMask call).getD []).map
    (XbigintChunk.leafClass (xbigintOrdinal call)))

/-- **The word offsets of a RAM side**: the words of the input ports before the call, and the
four words of the output port, the last port, after it.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::ram_offsets` -/
def xbigintRamOffsets (call : Call) : XbigintRamSide → List ℕ
  | .pre => List.range ((Bigint.portKinds call).length * 4 - 4)
  | .post => List.range' ((Bigint.portKinds call).length * 4 - 4) 4

/-- **The word offsets of a native piece's weights**: the offsets of the side's RAM chunks, in
chunk order. `BigintChunk::weight` appends a weight at the next offset.
`crates/binary-jolt-verifier/src/bitz/leaves/compile.rs:190-206` (`BigintChunk::weight`) -/
def xbigintChunkOffsets (chunks : List XbigintChunk) (side : XbigintRamSide) : List ℕ :=
  chunks.filterMap fun
    | .ram s offset => if s = side then some offset else none
    | .advice .. => none

/-- The word offsets of a RAM side of the class with ordinal `ordinal`, none past the catalogue.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::ram_offsets` -/
def xbigintLayoutOffsets (ordinal : ℕ) (side : XbigintRamSide) : List ℕ :=
  ((xbigintCallOf? ordinal).map fun call => xbigintRamOffsets call side).getD []

/-! ### The layout of the plan -/

/-- **The Xbigint calls of the plan**, in flavour order: those with a positive capacity.
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs::IntegerLayout::bigint_blocks` -/
def planXbigintCalls (capacities : CatalogueClass → ℕ) : List Call :=
  bigintCatalogue.filter fun call => decide (0 < capacities (.bigint call))

/-- **The slot of rank `rank` of class `cls`**: the slot of the span of the class that holds the
rank, at the rank's offset from the span's first rank.
`crates/binary-jolt-prover/src/bitz/witness/packed.rs:400` (`PackedLogical::new_bigint`) -/
def planRankSlot (capacities : CatalogueClass → ℕ) (cls : CatalogueClass) (rank : ℕ) :
    Option ℕ :=
  ((classSpans capacities).find? fun span => decide (span.cls = cls ∧ span.firstRank ≤ rank ∧
      rank < span.firstRank + 2 ^ span.logHeight)).map fun span =>
    span.slotBase + (rank - span.firstRank)

/-- **The place of bit `bit` of record `record` of the class with ordinal `ordinal`**: the bit's
position in the record's slot, if it is below $2^n$.
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs:426` (`IntegerLayout::from_bigint_plan`) -/
def planXbigintPosition (capacities : CatalogueClass → ℕ)
    (widenMask logBits ordinal record bit : ℕ) : Option (Fin (2 ^ logBits)) :=
  (xbigintCallOf? ordinal).bind fun call =>
    (planRankSlot capacities (.bigint call) record).bind fun slot =>
      ((planLayout capacities widenMask).bitPosition slot bit).bind fun position =>
        if h : position < 2 ^ logBits then some ⟨position, h⟩
        else none

/-- **Rust's Xbigint layout of the plan.** The classes are those of each call with a positive
capacity, in flavour order; the live records of a class are its live count `counts`.
`crates/binary-jolt-verifier/src/bitz/leaves/compile/sizes.rs:65-84` (`original_sizes`) -/
def planXbigintLayout (capacities counts : CatalogueClass → ℕ) (widenMask logBits : ℕ) :
    XbigintLayout logBits where
  classes := (planXbigintCalls capacities).flatMap (xbigintClasses widenMask)
  position := planXbigintPosition capacities widenMask logBits
  count ordinal := ((xbigintCallOf? ordinal).map fun call => counts (.bigint call)).getD 0
  offsets := xbigintLayoutOffsets

/-- The place of a record bit, as a number: the bit's position in the record's slot, if it is
below $2^n$. -/
theorem planXbigintPosition_map_val (capacities : CatalogueClass → ℕ) (widenMask logBits ordinal
    record bit : ℕ) :
    (planXbigintPosition capacities widenMask logBits ordinal record bit).map Fin.val =
      (xbigintCallOf? ordinal).bind fun call =>
        (planRankSlot capacities (.bigint call) record).bind fun slot =>
          ((planLayout capacities widenMask).bitPosition slot bit).bind fun position =>
            if position < 2 ^ logBits then some position
            else none := by
  unfold planXbigintPosition
  rcases xbigintCallOf? ordinal with _ | call
  · rfl
  rcases hs : planRankSlot capacities (.bigint call) record with _ | slot
  · simp [hs]
  rcases hp : (planLayout capacities widenMask).bitPosition slot bit with _ | position
  · simp [hs, hp]
  by_cases h : position < 2 ^ logBits <;> simp [hs, hp, h]

/-! ### The compiled pieces -/

namespace XbigintLayout

variable {logBits : ℕ} (layout : XbigintLayout logBits)

/-- The query weight pulled back along the placement to a chunk from bit `first`. -/
def pullback (weight : Fin (2 ^ logBits) → ConcreteBF128Ghash) (ordinal first : ℕ) :
    XbigintWeight := fun record b =>
  match layout.position ordinal record (first + b) with
  | none => 0
  | some index => weight index

/-- **A class's piece with the compiled weights**: the pulled-back weight of an advice chunk, or
one pulled-back weight per word offset `wordOffsets` of a native class, in order.
`crates/binary-jolt-verifier/src/bitz/leaves/compile.rs:644-686` (`bigint_original`) -/
def compiledPiece (weight : Fin (2 ^ logBits) → ConcreteBF128Ghash)
    (wordOffsets : ℕ → XbigintRamSide → List ℕ) (value : ConcreteBF128Ghash) :
    XbigintLeafClass → XbigintBoundLeaf
  | .advice ordinal firstBit bits =>
    ⟨.advice ordinal firstBit bits, .original (layout.pullback weight ordinal firstBit), value⟩
  | .native ordinal side =>
    ⟨.native ordinal side, .offsets ((wordOffsets ordinal side).map fun k =>
      (k, layout.pullback weight ordinal (64 * k))), value⟩

end XbigintLayout

/-- **The word offsets of the plan's compiled native pieces**: those of the side's RAM chunks. -/
def planChunkOffsets (widenMask ordinal : ℕ) (side : XbigintRamSide) : List ℕ :=
  ((xbigintCallOf? ordinal).map fun call =>
    xbigintChunkOffsets ((xbigintChunks widenMask call).getD []) side).getD []

/-! ### The chunks do not depend on the widen mask -/

/-- One rectangle from bit zero that is at least as wide as the record reads the whole record. -/
theorem xbigintRectangleChunks_of_le {call : Call} {logWidth : ℕ}
    (h : Bigint.logicalBits call ≤ 2 ^ logWidth) :
    xbigintRectangleChunks call 0 logWidth =
      xbigintChunksBetween (xbigintRamBits call) 0 (Bigint.logicalBits call) := by
  rw [xbigintRectangleChunks, Nat.zero_add, min_eq_right h]

/-- **The chunks of a class's first span are those of the whole record**, for every widen mask:
a single widened rectangle reads the record clipped to its width, and the split rectangles of
`MULMOD` meet at multiples of 64 bits. -/
theorem xbigintChunks_eq (widenMask : ℕ) (call : Call) :
    xbigintChunks widenMask call =
      xbigintChunksBetween (xbigintRamBits call) 0 (Bigint.logicalBits call) := by
  have single : ∀ (f : ClassPiece → Option (List XbigintChunk)) (piece : ClassPiece),
      Option.map List.flatten ([piece].mapM f) = f piece := fun f piece => by
    cases h : f piece <;> simp [h]
  unfold xbigintChunks ClassSpan.pieces
  dsimp only
  split
  · rw [single]
    exact xbigintRectangleChunks_of_le (Nat.le_pow_clog (by decide) _)
  · rename_i h
    cases call with
    | mulmod m =>
      have ram : xbigintRamBits (.mulmod m) = 768 := by
        simp only [xbigintRamBits, Bigint.portKinds, Bigint.portWidth, List.length_cons,
          List.length_nil]
      have width : Bigint.logicalBits (.mulmod m) = 1281 := by
        simp only [Bigint.logicalBits, Bigint.portWidth]
      have width' : CatalogueClass.logicalBits (.bigint (.mulmod m)) = 1281 := width
      simp only [xbigintRectangleChunks, ram, width, width']
      cases m <;> decide
    | invmod m =>
      exact absurd (Bool.or_eq_true_iff.mpr (Or.inl (show isPowerOfTwo 1024 = true by decide))) h

/-- The word offsets of each class's RAM chunks are the side's RAM offsets. -/
private theorem chunkOffsets_eq : ∀ flavour : Fin 10,
    xbigintChunkOffsets ((xbigintChunksBetween (xbigintRamBits (Ports.bigintCall flavour)) 0
        (Bigint.logicalBits (Ports.bigintCall flavour))).getD []) .pre =
      xbigintRamOffsets (Ports.bigintCall flavour) .pre ∧
    xbigintChunkOffsets ((xbigintChunksBetween (xbigintRamBits (Ports.bigintCall flavour)) 0
        (Bigint.logicalBits (Ports.bigintCall flavour))).getD []) .post =
      xbigintRamOffsets (Ports.bigintCall flavour) .post := by
  decide

/-- **The compiled weights of a native piece sit at the side's RAM offsets**, for every widen
mask: the RAM chunks of the pre side are the words of the input ports, and those of the post
side the four words of the output port, in order. So `BigintChunk::weight` builds the offsets
that the RAM gather reads.
`crates/binary-jolt-verifier/src/bitz/leaves/compile.rs:190-206` (`BigintChunk::weight`),
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::ram_offsets` -/
theorem planChunkOffsets_eq (widenMask : ℕ) :
    planChunkOffsets widenMask = xbigintLayoutOffsets := by
  funext ordinal side
  unfold planChunkOffsets xbigintLayoutOffsets xbigintCallOf?
  split
  · rename_i h
    simp only [Option.map_some, Option.getD_some, xbigintChunks_eq]
    cases side
    · exact (chunkOffsets_eq ⟨ordinal, h⟩).1
    · exact (chunkOffsets_eq ⟨ordinal, h⟩).2
  · rfl

/-- **Every class's compiled piece binds it** (`XbigintLayout.Binds`) in Rust's layout of the
plan: the piece has the class and the value, its weights pull back the query weight along the
placement, and a native piece's weights sit at the side's RAM offsets.
`crates/binary-jolt-verifier/src/bitz/leaves/compile.rs:644-686` (`bigint_original`) -/
theorem planXbigintLayout_binds (capacities counts : CatalogueClass → ℕ)
    (widenMask logBits : ℕ) (weight : Fin (2 ^ logBits) → ConcreteBF128Ghash)
    (cls : XbigintLeafClass) (value : ConcreteBF128Ghash) :
    (planXbigintLayout capacities counts widenMask logBits).Binds weight cls value
      ((planXbigintLayout capacities counts widenMask logBits).compiledPiece weight
        (planChunkOffsets widenMask) value cls) := by
  cases cls with
  | advice ordinal firstBit bits =>
    exact ⟨rfl, rfl, fun _ _ _ _ => rfl, fun _ _ _ h => nomatch h⟩
  | native ordinal side =>
    refine ⟨rfl, rfl, fun entry hentry => ?_, fun o s weights h hw => ?_⟩
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hentry
      exact fun _ _ _ _ => rfl
    · cases h
      cases hw
      rw [List.map_map, Function.comp_def, List.map_id'' fun _ => rfl, planChunkOffsets_eq]
      rfl

/-! ### A small plan -/

/-- One `MULMOD` class over the secp256k1 base field with capacity two. -/
private def smallCapacities : CatalogueClass → ℕ
  | .bigint (.mulmod .secp256k1Base) => 2
  | _ => 0

example : (planXbigintLayout smallCapacities smallCapacities 0 12).classes.length = 11 := by
  decide

/-- The small plan's one span. -/
private theorem smallSpans :
    classSpans smallCapacities = [⟨.bigint (.mulmod .secp256k1Base), 0, 1, 0⟩] := by
  rw [classSpans, List.mergeSort_of_pairwise (by decide +kernel)]
  decide +kernel

example : ((planXbigintLayout smallCapacities smallCapacities 0
    (planLayout smallCapacities 0).logBits).position 0 1 5).map Fin.val =
    some 1029 := by
  rw [show (planXbigintLayout smallCapacities smallCapacities 0 _).position =
    planXbigintPosition smallCapacities 0 _ from rfl, planXbigintPosition_map_val]
  simp only [planRankSlot, planLayout, classBitCount, classPieces, smallSpans]
  rw [List.mergeSort_of_pairwise (by decide +kernel)]
  decide +kernel

example : planChunkOffsets 0 0 .post = [8, 9, 10, 11] := by decide

example : (planXbigintLayout smallCapacities smallCapacities 0 12).offsets 0 .pre =
    List.range 8 := by decide

example : planRankSlot smallCapacities (.bigint (.mulmod .secp256k1Base)) 1 = some 1 := by
  rw [planRankSlot, smallSpans]
  decide

end BinaryJoltQed.Piop.Integer
