import BinaryJoltQed.Piop.Integer.Proofs.Bigint.LayoutXbigint
import BinaryJoltQed.Piop.Integer.Proofs.Bigint.RecordBits
import BinaryJoltQed.Protocol.Constraints.Indices

/-!
# An Xbigint record from its source words

The leaf compiler reads an Xbigint record's logical bits from three sources, one 64-bit word at a
time (`crates/binary-jolt-verifier/src/bitz/leaves/compile.rs:130-163`,
`BigintChunk::for_rectangle`): the words of the input ports in RAM before the call, the words of
the output port in RAM after it, and the advice words. The last advice chunk of `MULMOD` holds
one bit. This file builds the record from those words and shows that its logical bits are the
words' bits below the class width: reading a record from bits is the inverse of
`Bigint.logicalBit`.

## Main definitions

* `Bigint.recordOfBits`: the record whose views are read from logical bits.
* `XbigintSourceWords`, `XbigintSourceWords.bit`, `XbigintSourceWords.record`: the source words
  of a record, the logical bit they give, and the record they give.

## Main statements

* `Bigint.logicalBit_recordOfBits`: the logical bits of the record read from bits are those bits
  below the class width, and zero past it.
* `Bigint.viewValues_recordOfBits_logicalBit`: reading a fitting record's logical bits back gives
  its view values.
* `Bigint.logicalBit_reduceToWidths`: cutting a fitting record to its widths keeps its bits.
* `XbigintSourceWords.logicalBit_record`: the logical bits of the record of source words are the
  words' bits below the class width.
-/

namespace BinaryJoltQed.Piop.Bigint

open Ext.Bigint (Call)
open Integer (CatalogueClass)

/-- **The record whose views are read from logical bits.** View `kind` is the number whose bit
$i$ is logical bit $\mathrm{offset} + i$, for $i$ below the view's width. `A` of `INVMOD` is no
view and reads zero.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::read_slice` -/
def recordOfBits (call : Call) (bits : ℕ → Bool) : RecordValues :=
  let read : ViewKind → ℕ := fun kind =>
    (CatalogueClass.bigint call).decodedViews bits (viewIndex call kind)
  ⟨read .a, read .b, read .c, read .slack, read .quotient⟩

/-- The views of an instruction are distinct. -/
theorem viewKinds_nodup (call : Call) : (viewKinds call).Nodup := by
  rcases call with m | m <;> simp [viewKinds, portKinds]

/-- The view values of the record read from bits are the views decoded from those bits. -/
theorem viewValues_recordOfBits (call : Call) (bits : ℕ → Bool) :
    viewValues call (recordOfBits call bits) = (CatalogueClass.bigint call).decodedViews bits := by
  funext view
  cases h : (viewKinds call)[view]? with
  | none =>
    simp only [viewValues, h, CatalogueClass.decodedViews, CatalogueClass.viewWidthAt,
      Option.map_none, Option.getD_none, List.range_zero, List.map_nil, List.sum_nil]
  | some kind =>
    obtain ⟨hlt, hk⟩ := List.getElem?_eq_some_iff.1 h
    have hidx : viewIndex call kind = view := by
      rw [← hk]
      exact (viewKinds_nodup call).idxOf_getElem view hlt
    simp only [viewValues, h]
    rw [← hidx]
    cases kind <;> rfl

/-- The record read from bits fits the widths of its views. -/
theorem recordOfBits_fits (call : Call) (bits : ℕ → Bool) :
    Fits call (recordOfBits call bits) := by
  intro kind hk
  have hlt : viewIndex call kind < (viewKinds call).length := List.idxOf_lt_length_of_mem hk
  have hget : (viewKinds call)[viewIndex call kind]? = some kind := by
    rw [List.getElem?_eq_getElem hlt]
    exact congrArg some (List.getElem_idxOf hlt)
  have hwidth : (CatalogueClass.bigint call).viewWidthAt (viewIndex call kind) =
      viewWidth call kind := by
    simp only [CatalogueClass.viewWidthAt, hget, Option.map_some, Option.getD_some]
  have hval : (recordOfBits call bits).get kind =
      viewValues call (recordOfBits call bits) (viewIndex call kind) := by
    simp only [viewValues, hget]
  rw [hval, viewValues_recordOfBits, ← hwidth]
  exact Protocol.sum_pow_lt _ _

/-- A fitting record has no set logical bit past the class width. -/
theorem logicalBit_eq_false_of_le (call : Call) {r : RecordValues} (hfit : Fits call r) {bit : ℕ}
    (hbit : logicalBits call ≤ bit) : logicalBit call r bit = false := by
  have packed := Integer.Records.packedViews_lt_and_testBit (viewOffset call) (viewValues call r)
    (CatalogueClass.bigint call).viewWidthAt (viewOffset_succ call)
    (viewValues_lt_of_fits call hfit) (viewKinds call).length
  rw [viewOffset_length] at packed
  exact Nat.testBit_lt_two_pow (packed.1.trans_le (Nat.pow_le_pow_right (by decide) hbit))

/-- Every logical bit below the class width lies in some view: at its offset plus an index below
its width. -/
theorem exists_view_of_lt (call : Call) {bit : ℕ} (hbit : bit < logicalBits call) :
    ∃ view < (viewKinds call).length, viewOffset call view ≤ bit ∧
      bit < viewOffset call view + (CatalogueClass.bigint call).viewWidthAt view := by
  have mono : Monotone (viewOffset call) :=
    monotone_nat_of_le_succ fun j => by rw [viewOffset_succ]; omega
  have hex : ∃ v, bit < viewOffset call (v + 1) :=
    ⟨(viewKinds call).length, (viewOffset_length call).symm ▸ hbit |>.trans_le
      (mono (Nat.le_succ _))⟩
  classical
  have lo : viewOffset call (Nat.find hex) ≤ bit := by
    rcases h : Nat.find hex with _ | v
    · simp [viewOffset]
    · have hmin := Nat.find_min hex (show v < Nat.find hex by omega)
      omega
  refine ⟨Nat.find hex, ?_, lo, ?_⟩
  · by_contra! hlen
    have := mono hlen
    rw [viewOffset_length] at this
    omega
  · rw [← viewOffset_succ]
    exact Nat.find_spec hex

/-- **Reading a record from bits is the inverse of `logicalBit`.** The logical bits of the record
read from `bits` are `bits` below the class width and zero past it. -/
theorem logicalBit_recordOfBits (call : Call) (bits : ℕ → Bool) (bit : ℕ) :
    logicalBit call (recordOfBits call bits) bit =
      (decide (bit < logicalBits call) && bits bit) := by
  by_cases hbit : bit < logicalBits call
  · obtain ⟨view, hview, lo, hi⟩ := exists_view_of_lt call hbit
    have hi' : bit - viewOffset call view < (CatalogueClass.bigint call).viewWidthAt view := by
      omega
    have key := logicalBit_viewOffset_add call (recordOfBits_fits call bits) hview hi'
    rw [Nat.add_sub_cancel' lo, viewValues_recordOfBits] at key
    rw [key, CatalogueClass.decodedViews, Protocol.Routes.testBit_sum_pow, decide_eq_true hi',
      decide_eq_true hbit]
    simp only [CatalogueClass.viewOffsetAt, Nat.add_sub_cancel' lo]
  · rw [logicalBit_eq_false_of_le call (recordOfBits_fits call bits) (Nat.le_of_not_lt hbit),
      decide_eq_false hbit, Bool.false_and]

/-- **Reading a fitting record's logical bits back gives its view values.** With
`logicalBit_recordOfBits` this makes `recordOfBits` and `logicalBit` inverse on fitting
records, up to `A` of `INVMOD`, which is no view. -/
theorem viewValues_recordOfBits_logicalBit (call : Call) {r : RecordValues} (hfit : Fits call r) :
    viewValues call (recordOfBits call (logicalBit call r)) = viewValues call r := by
  rw [viewValues_recordOfBits]
  exact CatalogueClass.decodedViews_bigint_record call hfit _ fun _ _ => rfl

/-- **Cutting a fitting record to its widths keeps its logical bits.** -/
theorem logicalBit_reduceToWidths (call : Call) {r : RecordValues} (hfit : Fits call r) :
    logicalBit call (reduceToWidths call r) = logicalBit call r := by
  have views : viewValues call (reduceToWidths call r) = viewValues call r := by
    funext view
    cases h : (viewKinds call)[view]? with
    | none => simp only [viewValues, h]
    | some kind =>
      have hget : (reduceToWidths call r).get kind = r.get kind % 2 ^ viewWidth call kind := by
        cases kind <;> rfl
      simp only [viewValues, h]
      rw [hget, Nat.mod_eq_of_lt (hfit kind (List.mem_of_getElem? h))]
  funext bit
  simp only [logicalBit, logicalValue, views]

end BinaryJoltQed.Piop.Bigint

namespace BinaryJoltQed.Piop.Integer

open Ext.Bigint (Call)

/-- **The source words of an Xbigint record.** `ram side k` is the 64-bit RAM word at word
offset `k` of the call's ports, before the call for `.pre` and after it for `.post`; `advice j`
is the advice word that holds the record's logical bits from $\mathit{ramBits} + 64 j$. The
advice words are cells of the configured table, at the committed integer sheets. The RAM words
are not: they are the RAM state at the call's port accesses, which the RAM read-checking argument
reduces to the table's address and increment columns and the initial memory image.
`crates/binary-jolt-verifier/src/bitz/leaves/compile.rs:130-163` (`BigintChunk::for_rectangle`),
`crates/binary-jolt-verifier/src/bitz/bridge/claims.rs::SourceId::native_value`
(the `RdOut` and `RamPost` case) -/
structure XbigintSourceWords where
  /-- The RAM word at a word offset, before or after the call. -/
  ram : XbigintRamSide → ℕ → ℕ
  /-- The advice word of each 64-bit advice chunk. -/
  advice : ℕ → ℕ

namespace XbigintSourceWords

/-- **Logical bit `bit` of a record from its source words.** A bit below the RAM bits is bit
`bit % 64` of the RAM word at offset `bit / 64`, read before the call below the output port and
after it in the output port; a later bit is read from the advice word of its chunk.
`crates/binary-jolt-verifier/src/bitz/leaves/compile.rs:148-162` -/
def bit (words : XbigintSourceWords) (call : Call) (bit : ℕ) : Bool :=
  if bit < xbigintRamBits call then
    let side := if bit < xbigintRamBits call - Bigint.portWidth then XbigintRamSide.pre
      else XbigintRamSide.post
    (words.ram side (bit / 64)).testBit (bit % 64)
  else (words.advice ((bit - xbigintRamBits call) / 64)).testBit ((bit - xbigintRamBits call) % 64)

/-- **The record of source words**: its views read from the words' logical bits. -/
def record (words : XbigintSourceWords) (call : Call) : Bigint.RecordValues :=
  Bigint.recordOfBits call (words.bit call)

/-- **The logical bits of the record of source words are the words' bits** below the class
width, and zero past it. -/
theorem logicalBit_record (words : XbigintSourceWords) (call : Call) (bit : ℕ) :
    Bigint.logicalBit call (words.record call) bit =
      (decide (bit < Bigint.logicalBits call) && words.bit call bit) :=
  Bigint.logicalBit_recordOfBits call _ bit

/-- The record of source words fits the widths of its views. -/
theorem record_fits (words : XbigintSourceWords) (call : Call) :
    Bigint.Fits call (words.record call) :=
  Bigint.recordOfBits_fits call _

end XbigintSourceWords

end BinaryJoltQed.Piop.Integer
