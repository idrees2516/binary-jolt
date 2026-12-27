import BinaryJoltQed.Spec.Full.Epoch1.Census
import BinaryJoltQed.InstructionSet.Sets.Keccak
import BinaryJoltQed.Piop.Bigint.Proofs.Class
import BinaryJoltQed.Piop.Integer.Proofs.Bigint.Layout.Encoded

/-!
# The tracer's Xbigint outputs in an honest run

Rust's prover packs each live Xbigint record from the outputs that the tracer records. The
tracer computes the result of a call on a fresh run. On replay it reads the result from the
tape and computes only the slack and the quotient. So the honest run must say what the recorded
results are. This file states it as one hypothesis, `TracedBigintOutputsHonest`. Each live
record of a class is packed from a step of the run of the class's flavour. Its result is the
call's result on the operands in the state before that step.

The front's completeness premise `hlive` asks that each live record be Rust's encoding of some
operands. It follows from the hypothesis (`encode_of_tracedBigintOutputsHonest`).

## Main definitions

* `bigintStepOperands`: the operands of an Xbigint step, read from the Sail state.
* `tracedBigintRecord`: the record that Rust packs from a call's operands and result.
* `TracedBigintOutputsHonest`: the hypothesis on the run's Xbigint outputs.

## Main statements

* `encode_of_tracedBigintOutputsHonest`: the hypothesis gives `hlive`.
* `planFront_complete_of_traced`: the front is complete on encoded M records and honestly traced
  Xbigint records.
-/

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open scoped ENNReal
open Interactive
open BinaryJoltQed.Full (InstructionSet)
open BinaryJoltQed.Spec.Full.Epoch1 (RecordTyping stepType)
open BinaryJoltQed.Piop.Integer (CatalogueClass planLayout planRecords planIntegerSystem
  integerLanguage bitQueryLanguage bitzFront bitzFrontProtocolSpec primeAbortProbability)
open Ext.Bigint (Call)

/-- **The operands $(A, B)$ of an Xbigint step**, read from the Sail state before the step.
`MULMOD` reads $A$ at `x10` and $B$ at `x11`. `INVMOD` reads $B$ at `x10` and has $A = 0$.

How to read it: registers come from `Spec.sailRegister`. Memory words come from Sail's bytes,
little-endian, as `Full.Keccak.sailWord` reads them.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::pack_outputs` -/
def bigintStepOperands (call : Call) (state : SailState) : ℕ × ℕ :=
  Bigint.operands call (Spec.sailRegister state) (BinaryJoltQed.Full.Keccak.sailWord state.mem)

/-- **The record that Rust packs from a call's operands and its recorded result** $C$. The slack
is $p - 1 - C$. The quotient is that of $A B$ for `MULMOD` and of $C B$ for `INVMOD`, by $p$.

Rust computes the slack and the quotient from the recorded result, also on replay.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintOutputs::from_words_with_result`,
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::pack_outputs` -/
def tracedBigintRecord (call : Call) (operands : ℕ × ℕ) (result : ℕ) : Bigint.RecordValues :=
  ⟨operands.1, operands.2, result, Bigint.modulus call - 1 - result,
    Bigint.honestQuotient call operands.1 operands.2 result⟩

/-- **The tracer's Xbigint outputs are honest.** Take a run, given by its states, and the live
records of each class. Each live record of an Xbigint class, below its live count, is packed from
some step of the run. That step has the record type of the class's flavour. The recorded result
is the call's result on the operands in the state before the step.

How to read it: `states` and `stepType` are those of `HonestRunsTo`. `counts` are the declared
live counts, which `CensusExact` makes the run's counts. The hypothesis does not say that two
ranks name different steps; completeness of the front does not need it.

Why it is a hypothesis: the tracer computes the result on a fresh run. On replay it takes the
result from the tape, so an honest tape is what makes the recorded result the call's result.
`crates/binary-jolt-tracer/src/source_trace/bigint.rs:277,281` (`modular_result`),
`crates/binary-jolt-tracer/src/source_trace/segment/replay/exec.rs::execute_port_mini`,
`crates/binary-jolt-prover/src/prover/bigint.rs::BigintRecords::place_calls` -/
def TracedBigintOutputsHonest {I : InstructionSet} (typing : RecordTyping I) (prog : I.Program)
    {n : ℕ} (states : Fin (n + 1) → SailState) (counts : CatalogueClass → ℕ)
    (live : (cls : CatalogueClass) → ℕ → cls.Record) : Prop :=
  ∀ (call : Call) (rank : ℕ), rank < counts (.bigint call) →
    ∃ (step : Fin n) (result : ℕ),
      stepType typing prog (states step.castSucc) =
        some (.bigint (Ports.bigintFlavour call)) ∧
      Bigint.compute call (bigintStepOperands call (states step.castSucc)).1
        (bigintStepOperands call (states step.castSucc)).2 = some result ∧
      live (.bigint call) rank =
        tracedBigintRecord call (bigintStepOperands call (states step.castSucc)) result

/-- The $A$ view that Rust packs from read operands is the operand $A$ itself. -/
theorem packedA_operands (call : Call) (regs : Rv64i.Reg → Rv64i.Word) (mem : Ext.Mem) :
    Bigint.packedA call (Bigint.operands call regs mem).1 = (Bigint.operands call regs mem).1 := by
  rcases call with m | m <;> rfl

/-- **Honestly traced records are Rust's encodings.** This is the premise `hlive` of
`Integer.planFront_complete`. Each live Xbigint record is the encoding of the operands of its
step. The operands fit their ports, since each is four words.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::encode` -/
theorem encode_of_tracedBigintOutputsHonest {I : InstructionSet} {typing : RecordTyping I}
    {prog : I.Program} {n : ℕ} {states : Fin (n + 1) → SailState}
    {counts : CatalogueClass → ℕ}
    {live : (cls : CatalogueClass) → ℕ → cls.Record}
    (h : TracedBigintOutputsHonest typing prog states counts live) :
    ∀ (call : Call) (rank : ℕ), rank < counts (.bigint call) →
      ∃ a b, Bigint.encode call a b = some (live (.bigint call) rank) := by
  intro call rank hr
  obtain ⟨step, result, -, hc, hrec⟩ := h call rank hr
  refine ⟨(bigintStepOperands call (states step.castSucc)).1,
    (bigintStepOperands call (states step.castSucc)).2, ?_⟩
  simp only [bigintStepOperands] at hc hrec ⊢
  rw [hrec, Bigint.encode, ite_eq_left (Bigint.operandsFit_operands _ _ _), packedA_operands, hc]
  rfl

/-- **Completeness of the front on the honest records.** Take the plan's capacities and widen
mask, a run and the live records of each class. The honest prover's bit vector satisfies the
layout's integer equations. The honest run is accepted with a true bit query, except with the
sampler's abort probability.

Why each premise is there:
* `hencoded` says each live M record is Rust's honest M record of some source words.
* `htraced` says the tracer's Xbigint outputs of the run are honest.
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream`,
`crates/binary-jolt-prover/src/prover/bigint.rs::BigintRecords::place_calls` -/
theorem planFront_complete_of_traced {I : InstructionSet} (typing : RecordTyping I)
    (prog : I.Program) {n : ℕ} (states : Fin (n + 1) → SailState)
    (capacities counts : CatalogueClass → ℕ) (widenMask : ℕ)
    (live : (cls : CatalogueClass) → ℕ → cls.Record)
    (htraced : TracedBigintOutputsHonest typing prog states counts live)
    (hencoded : ∀ (op : Integer.Records.MOpcode) (rank : ℕ), rank < counts (.m op) →
      ∃ a b, live (.m op) rank = op.encode a b)
    (source : Integer.PrimeSource) :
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
  Integer.planFront_complete_of_encoded capacities counts widenMask live
    (encode_of_tracedBigintOutputsHonest htraced) hencoded source

end BinaryJoltQed.Piop.Composition.Full
