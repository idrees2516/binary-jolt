import BinaryJoltQed.Piop.Integer.Proofs.Bigint.Layout.Records
import BinaryJoltQed.Piop.Integer.Records.Proofs.Leaf.Bits

/-!
# The plan's records have no set bit past their class width

Rust's prover copies only the logical bits below a class's width. The plan's honest bit vector
reads every column of a piece, the padded ones too. The two agree because every record of the
plan has zero bits past its width.

An M record always fits: each view value is reduced to its width. An Xbigint record fits when
each view fits its width. Rust's encoder and its padding record give such records.

## Main statements

* `CatalogueClass.recordBit_m_eq_false`: an M record has no set bit past its width.
* `Bigint.logicalBit_eq_false_of_fits`: neither has a fitting Xbigint record.
* `recordsFitWidth`, `recordsFitWidth_of_encode`: `RecordsFitWidth` for fitting live records,
  and for the live records of Rust's encoder.
-/

namespace BinaryJoltQed.Piop.Integer

open Ext.Bigint (Call)

/-- **An M record has no set logical bit past its class width.** Every view value is reduced to
its width, so the packed views stay below $2^b$ for the width $b$.
`crates/binary-jolt-arith/src/integer/class.rs::IntegerClass::logical_bits` -/
theorem CatalogueClass.recordBit_m_eq_false (op : Records.MOpcode)
    (record : (CatalogueClass.m op).Record) {bit : ℕ}
    (hbit : (CatalogueClass.m op).logicalBits ≤ bit) :
    (CatalogueClass.m op).recordBit record bit = false :=
  Nat.testBit_lt_two_pow ((Records.LeafProof.packed_bits op record).1.trans_le
    (Nat.pow_le_pow_right (by decide) hbit))

/-- **A fitting Xbigint record's views stay below $2^b$** for the class width $b$.

The premise `hfit` asks each view to fit its width.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::pack_outputs` -/
theorem Bigint.logicalValue_lt_of_fits (call : Call) {r : Bigint.RecordValues}
    (hfit : Bigint.Fits call r) : Bigint.logicalValue call r < 2 ^ Bigint.logicalBits call := by
  obtain ⟨lt, -⟩ := Records.packedViews_lt_and_testBit (Bigint.viewOffset call)
    (Bigint.viewValues call r) (CatalogueClass.bigint call).viewWidthAt (Bigint.viewOffset_succ call)
    (Bigint.viewValues_lt_of_fits call hfit) (Bigint.viewKinds call).length
  rw [Bigint.viewOffset_length] at lt
  exact lt

/-- **A fitting Xbigint record has no set logical bit past its class width.**

The premise `hfit` asks each view to fit its width.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::pack_outputs` -/
theorem Bigint.logicalBit_eq_false_of_fits (call : Call) {r : Bigint.RecordValues}
    (hfit : Bigint.Fits call r) {bit : ℕ} (hbit : Bigint.logicalBits call ≤ bit) :
    Bigint.logicalBit call r bit = false :=
  Nat.testBit_lt_two_pow ((Bigint.logicalValue_lt_of_fits call hfit).trans_le
    (Nat.pow_le_pow_right (by decide) hbit))

/-- **The plan's records have no set bit past their width**, when every live Xbigint record
fits its views' widths. M records and padding records always fit.

The premise `hfit` asks each live Xbigint record to fit. Rust's records are bit strings of the
class width, so a view value past its width has no Rust counterpart.
`crates/binary-jolt-prover/src/bitz/witness/packed.rs:439` (`copy_bits`) -/
theorem recordsFitWidth (counts : CatalogueClass → ℕ)
    (live : (cls : CatalogueClass) → ℕ → cls.Record)
    (hfit : ∀ (call : Call) (rank : ℕ), rank < counts (.bigint call) →
      Bigint.Fits call (live (.bigint call) rank)) :
    RecordsFitWidth counts live := by
  rintro (op | call) rank bit hbit
  · exact CatalogueClass.recordBit_m_eq_false op _ hbit
  · unfold CatalogueClass.recordAtRank
    split_ifs with hr
    · exact Bigint.logicalBit_eq_false_of_fits call (hfit call rank hr) hbit
    · exact Bigint.logicalBit_eq_false_of_fits call (Bigint.dummyRecord_fits call) hbit

/-- **The plan's records have no set bit past their width**, when every live Xbigint record
comes from Rust's encoder.

The premise `hlive` says each live Xbigint record is the encoding of some operands.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::encode` -/
theorem recordsFitWidth_of_encode (counts : CatalogueClass → ℕ)
    (live : (cls : CatalogueClass) → ℕ → cls.Record)
    (hlive : ∀ (call : Call) (rank : ℕ), rank < counts (.bigint call) →
      ∃ a b, Bigint.encode call a b = some (live (.bigint call) rank)) :
    RecordsFitWidth counts live :=
  recordsFitWidth counts live fun call rank hr => by
    obtain ⟨a, b, h⟩ := hlive call rank hr
    exact Bigint.encode_fits call h

end BinaryJoltQed.Piop.Integer
