import BinaryJoltQed.Piop.Integer.Proofs.Bigint.Residual
import BinaryJoltQed.Piop.Integer.Proofs.Bigint.Layout.Records
import BinaryJoltQed.Piop.Integer.Records.Proofs.Records

/-!
# Completeness of the Xbigint front on the plan's layout

The front's completeness, `ClassLayout.classFront_complete`, takes a layout and a premise on
every slot's bits. On the plan's layout with the honest bit vector of `planRecords`, the slot
premise reduces to a premise on records: each record satisfies its class equations on any bits
that agree with its logical bits. For Xbigint records from Rust's encoder this is proved. For M
records it is proved from their class equations. The padding record meets them, and each live
record must meet them.

## Main statements

* `planLayout_slotsInBlocks`: every used slot's class is a block's class.
* `planLayout_residualBounded`: the plan's layout meets its residual bound.
* `planIntegerSystem`: the integer system of the plan's layout.
* `CatalogueClass.holdsOnBits_bigint_encode`, `CatalogueClass.holdsOnBits_bigint_padding`: an
  encoded or a padding Xbigint record satisfies its class equations on its bits.
* `CatalogueClass.holdsOnBits_m`: an M record satisfies its class equations on its bits when it
  satisfies them on its views.
* `planFront_complete`: the front is complete on the plan's honest bit vector.
-/

namespace BinaryJoltQed.Piop.Integer

open scoped ENNReal
open Interactive
open Ext.Bigint (Call)

/-- **A record satisfies its class equations on its bits.** Take any bits that agree with the
record's logical bits below the class width. The class equations hold on the views decoded from
them. -/
def CatalogueClass.HoldsOnBits (cls : CatalogueClass) (record : cls.Record) : Prop :=
  ∀ bits : ℕ → Bool, (∀ i < cls.logicalBits, bits i = cls.recordBit record i) →
    cls.EquationsHoldOn (cls.decodedViews bits)

/-- **An encoded Xbigint record satisfies its class equations on its bits.**
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::encode` -/
theorem CatalogueClass.holdsOnBits_bigint_encode (call : Call) {a b : ℕ}
    {r : Bigint.RecordValues} (h : Bigint.encode call a b = some r) :
    (CatalogueClass.bigint call).HoldsOnBits r := fun bits hbits => by
  rw [CatalogueClass.decodedViews_bigint_record call (Bigint.encode_fits call h) _ hbits]
  exact Bigint.encode_equationsHold call h

/-- **The Xbigint padding record satisfies its class equations on its bits.**
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::dummy` -/
theorem CatalogueClass.holdsOnBits_bigint_padding (call : Call) :
    (CatalogueClass.bigint call).HoldsOnBits (CatalogueClass.bigint call).padding :=
  fun bits hbits => by
    rw [CatalogueClass.decodedViews_bigint_record call (Bigint.dummyRecord_fits call) _ hbits]
    exact Bigint.dummyRecord_equationsHold call

/-- **Every Xbigint record of the plan satisfies its class equations on its bits**, when each
live record comes from Rust's encoder.

The premise `hlive` says each live record of an Xbigint class is the encoding of some operands.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::encode` -/
theorem CatalogueClass.holdsOnBits_bigint_recordAtRank (counts : CatalogueClass → ℕ)
    (live : (cls : CatalogueClass) → ℕ → cls.Record)
    (hlive : ∀ (call : Call) (rank : ℕ), rank < counts (.bigint call) →
      ∃ a b, Bigint.encode call a b = some (live (.bigint call) rank))
    (call : Call) (rank : ℕ) :
    (CatalogueClass.bigint call).HoldsOnBits
      ((CatalogueClass.bigint call).recordAtRank counts live rank) := by
  by_cases hr : rank < counts (.bigint call)
  · obtain ⟨a, b, h⟩ := hlive call rank hr
    simpa only [recordAtRank, hr, ↓reduceIte] using holdsOnBits_bigint_encode call h
  · simpa only [recordAtRank, hr, ↓reduceIte] using holdsOnBits_bigint_padding call

/-- **The views an M class decodes from bits are the M decoder's views.** -/
theorem CatalogueClass.decodedViews_m (op : Records.MOpcode) (bits : ℕ → Bool) :
    (CatalogueClass.m op).decodedViews bits = Records.decodedViews op bits :=
  rfl

/-- **An M record satisfies its class equations on its bits**, when it satisfies them on its
view values. Bits that agree with the record's logical bits decode to its view values. -/
theorem CatalogueClass.holdsOnBits_m (op : Records.MOpcode) {record : Records.MRecord}
    (h : Records.ClassEquationsHold op record) : (CatalogueClass.m op).HoldsOnBits record :=
  fun bits hbits => by
    rw [CatalogueClass.decodedViews_m, Records.decodedViews_record op record bits hbits]
    exact h

/-- **Every M record of the plan satisfies its class equations on its bits**, when each live M
record satisfies its class equations.

The premise `hm` is the validity of the live M records. The padding record meets the equations
by `Records.dummyRecord_checks`.
`crates/binary-jolt-arith/src/integer/rv64m.rs::MOpcode::dummy` -/
theorem CatalogueClass.holdsOnBits_m_recordAtRank (counts : CatalogueClass → ℕ)
    (live : (cls : CatalogueClass) → ℕ → cls.Record)
    (hm : ∀ (op : Records.MOpcode) (rank : ℕ), rank < counts (.m op) →
      Records.ClassEquationsHold op (live (.m op) rank))
    (op : Records.MOpcode) (rank : ℕ) :
    (CatalogueClass.m op).HoldsOnBits ((CatalogueClass.m op).recordAtRank counts live rank) := by
  by_cases hr : rank < counts (.m op)
  · simp only [recordAtRank, hr, ↓reduceIte]
    exact holdsOnBits_m op (hm op rank hr)
  · simp only [recordAtRank, hr, ↓reduceIte]
    exact holdsOnBits_m op (Records.dummyRecord_checks op).2.2.2.1

/-- **Every used slot of the plan has a block's class.** The blocks are the spans' classes. -/
theorem planLayout_slotsInBlocks (capacities : CatalogueClass → ℕ) (widenMask : ℕ) :
    (planLayout capacities widenMask).SlotsInBlocks := by
  intro slot cls hc
  simp only [planLayout, Option.map_eq_some_iff] at hc
  obtain ⟨span, hs, rfl⟩ := hc
  exact List.mem_map.mpr ⟨span, List.mem_of_find?_eq_some hs, rfl⟩

/-- **Every block of the plan reads its forms on decoded bits**, given the Xbigint statement. -/
theorem planLayout_formsDecode (capacities : CatalogueClass → ℕ) (widenMask : ℕ)
    (decodes : BigintFormsDecode) :
    ∀ cls ∈ (planLayout capacities widenMask).blocks, cls.FormsDecode := by
  rintro (op | call) _
  · exact CatalogueClass.formsDecode_m op
  · exact decodes call

/-- **The plan's layout meets its residual bound**, since every used slot has a block's class.
`crates/binary-jolt-verifier/src/bitz/plan/mod.rs::plan_present_with` (`defect_bits`) -/
theorem planLayout_residualBounded (capacities : CatalogueClass → ℕ) (widenMask : ℕ) :
    (planLayout capacities widenMask).ResidualBounded :=
  (planLayout capacities widenMask).residualBounded (planLayout_slotsInBlocks capacities widenMask)

/-- **The integer system of the plan's layout**, with its residual bound. -/
abbrev planIntegerSystem (capacities : CatalogueClass → ℕ) (widenMask : ℕ) : IntegerSystem :=
  (planLayout capacities widenMask).toIntegerSystem
    (planLayout_residualBounded capacities widenMask)

/-- **The honest slot of the plan holds its rank's record.** -/
theorem planRecords_of_slotClass {capacities counts : CatalogueClass → ℕ} {widenMask : ℕ}
    (live : (cls : CatalogueClass) → ℕ → cls.Record) {slot : ℕ} {cls : CatalogueClass}
    (hc : (planLayout capacities widenMask).slotClass slot = some cls) :
    ∃ rank, planRecords capacities counts live slot cls = cls.recordAtRank counts live rank := by
  simp only [planLayout, Option.map_eq_some_iff] at hc
  obtain ⟨span, hs, -⟩ := hc
  exact ⟨span.firstRank + (slot - span.slotBase), by simp only [planRecords, hs]⟩

/-- **Completeness of the front on the plan's honest bit vector.** Take the plan's capacities and
widen mask, and the live records of each class. The honest prover's bit vector satisfies the
layout's integer equations. The honest run is accepted with a true bit query, except with the
sampler's abort probability.

Why each premise is there:
* `hlive` says each live Xbigint record comes from Rust's encoder. Rust packs the traced
  outputs, so this needs the tracer's outputs to be the honest ones.
* `hm` says each live M record satisfies its class equations on its view values.
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream`,
`crates/binary-jolt-prover/src/bitz/witness/packed.rs:400` (`PackedLogical::new_bigint`) -/
theorem planFront_complete (capacities counts : CatalogueClass → ℕ) (widenMask : ℕ)
    (live : (cls : CatalogueClass) → ℕ → cls.Record)
    (hlive : ∀ (call : Call) (rank : ℕ), rank < counts (.bigint call) →
      ∃ a b, Bigint.encode call a b = some (live (.bigint call) rank))
    (hm : ∀ (op : Records.MOpcode) (rank : ℕ), rank < counts (.m op) →
      Records.ClassEquationsHold op (live (.m op) rank))
    (source : PrimeSource) :
    ((), (planLayout capacities widenMask).logicalVector (planRecords capacities counts live)) ∈
        integerLanguage (planIntegerSystem capacities widenMask) ∧
      (Choreo.oracleReduction
          (bitzFront (planIntegerSystem capacities widenMask) source)).completeness
        (.ofStateless ⟨Choreo.uniformDraw (bitzFrontProtocolSpec source
          (planIntegerSystem capacities widenMask))⟩)
        {input | input.1 ∈ integerLanguage (planIntegerSystem capacities widenMask)}
        {output | output.1 ∈
          bitQueryLanguage (planIntegerSystem capacities widenMask)}
        (primeAbortProbability source) := by
  refine (planLayout capacities widenMask).classFront_complete
    (planLayout_residualBounded capacities widenMask)
    (planLayout_slotsInBlocks capacities widenMask)
    (planLayout_formsDecode capacities widenMask bigintFormsDecode) source _ ?_
  intro slot cls hc
  obtain ⟨rank, hr⟩ := planRecords_of_slotClass (counts := counts) live hc
  have holds : cls.HoldsOnBits (cls.recordAtRank counts live rank) := by
    rcases cls with op | call
    · exact CatalogueClass.holdsOnBits_m_recordAtRank counts live hm op rank
    · exact CatalogueClass.holdsOnBits_bigint_recordAtRank counts live hlive call rank
  refine holds _ fun i hi => ?_
  rw [planLayout_projectBit_logicalVector capacities widenMask _ slot.isLt hc hi, hr]

end BinaryJoltQed.Piop.Integer
