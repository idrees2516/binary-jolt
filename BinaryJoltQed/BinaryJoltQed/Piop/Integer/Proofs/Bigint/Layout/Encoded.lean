import BinaryJoltQed.Piop.Integer.Proofs.Bigint.Layout.Complete
import BinaryJoltQed.Piop.Integer.Proofs.Configured.Encoding

/-!
# Completeness of the Xbigint front on encoded records

`planFront_complete` asks that each live M record satisfy its class equations. Rust writes each
live M record with its honest encoder, `MOpcode::encode`. This file models that encoder for all
thirteen M opcodes and proves its records satisfy their class equations. The front is then
complete when every live record, M or Xbigint, comes from Rust's encoder.

## Main definitions

* `Records.MOpcode.encode`: the honest M record on two source words.

## Main statements

* `Records.MOpcode.classEquationsHold_encode`: an encoded M record satisfies its class
  equations.
* `classEquationsHold_of_encoded`: encoded live M records satisfy their class equations.
* `planFront_complete_of_encoded`: the front is complete when every live record is encoded.
-/

namespace BinaryJoltQed.Piop.Integer

open scoped ENNReal
open Interactive
open Ext.Bigint (Call)

/-- **The honest record of an M instruction on source words `a` and `b`.** Its destination word
is the ISA result. Its advice word, position and flags are those of the honest encoder.

Read the Lean as the class view of the machine record with these fields. The cycle field of the
machine record does not reach the class view, so it is zero here.
`crates/binary-jolt-arith/src/integer/rv64m.rs:356` (`MOpcode::encode`) -/
def Records.MOpcode.encode (op : Records.MOpcode) (a b : Rv64i.Word) : Records.MRecord :=
  classRecord ⟨0, op, a, b, op.eval a b, encodeIntegerFields op a b⟩

/-- **An encoded M record satisfies its class equations**, for every M opcode and all source
words. The proof reads the class equations off the full checks of the honest encoder.
`crates/binary-jolt-arith/src/integer/encoding.rs::Recipe::encode` -/
theorem Records.MOpcode.classEquationsHold_encode (op : Records.MOpcode) (a b : Rv64i.Word) :
    Records.ClassEquationsHold op (op.encode a b) :=
  (encodedChecks 0 op a b).1

/-- **Encoded live M records satisfy their class equations.** This is the premise `hm` of
`planFront_complete`.

The premise `hencoded` says each live M record is the honest record of some source words.
`crates/binary-jolt-arith/src/integer/rv64m.rs:356` (`MOpcode::encode`) -/
theorem classEquationsHold_of_encoded (counts : CatalogueClass → ℕ)
    (live : (cls : CatalogueClass) → ℕ → cls.Record)
    (hencoded : ∀ (op : Records.MOpcode) (rank : ℕ), rank < counts (.m op) →
      ∃ a b, live (.m op) rank = op.encode a b) :
    ∀ (op : Records.MOpcode) (rank : ℕ), rank < counts (.m op) →
      Records.ClassEquationsHold op (live (.m op) rank) := by
  intro op rank hr
  obtain ⟨a, b, h⟩ := hencoded op rank hr
  rw [h]
  exact op.classEquationsHold_encode a b

/-- **Completeness of the front when every live record is encoded.** Take the plan's capacities
and widen mask, and the live records of each class. The honest prover's bit vector satisfies the
layout's integer equations. The honest run is accepted with a true bit query, except with the
sampler's abort probability.

Why each premise is there:
* `hencoded` says each live M record is Rust's honest M record of some source words.
* `hlive` says each live Xbigint record is Rust's encoding of some operands.
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream`,
`crates/binary-jolt-arith/src/integer/rv64m.rs:356` (`MOpcode::encode`) -/
theorem planFront_complete_of_encoded (capacities counts : CatalogueClass → ℕ) (widenMask : ℕ)
    (live : (cls : CatalogueClass) → ℕ → cls.Record)
    (hlive : ∀ (call : Call) (rank : ℕ), rank < counts (.bigint call) →
      ∃ a b, Bigint.encode call a b = some (live (.bigint call) rank))
    (hencoded : ∀ (op : Records.MOpcode) (rank : ℕ), rank < counts (.m op) →
      ∃ a b, live (.m op) rank = op.encode a b)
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
        (primeAbortProbability source) :=
  planFront_complete capacities counts widenMask live hlive
    (classEquationsHold_of_encoded counts live hencoded) source

end BinaryJoltQed.Piop.Integer
