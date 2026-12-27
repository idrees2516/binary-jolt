import BinaryJoltQed.Piop.Composition.Full.Interface.TracedBigint
import BinaryJoltQed.Piop.Composition.Full.Interface.HonestRun

/-!
# The Xbigint records of a run, read from its trace

Rust's prover groups the run's Xbigint calls by flavour, in trace order. The record of rank `r`
of a flavour is packed from the `r`-th step of that flavour. This module defines those records
from the states of a run, `tracedBigintRecords`, and proves what the hypothesis
`TracedBigintOutputsHonest` asks of them.

* Distinct ranks name distinct steps (`bigintSteps_getElem_injective`).
* The number of records of a flavour is the census count (`bigintSteps_length`). Under an exact
  census, it is the header's live count (`CensusExact.bigintSteps_length`).
* The recorded result is `Bigint.compute` on the operands before the step, when that exists
  (`tracedBigintRecords_getElem`).

The tracer's result exists because the run retires each Xbigint step. This module names that
fact `BigintStepsHaveResults`. `BigintStepResults.lean` proves it for an admissible run of the
full set (`bigintStepsHaveResults_of_admissibleRun`).

## Main definitions

* `bigintSteps`: the steps of one flavour, in trace order.
* `tracedBigintRecords`: the record of each rank of a flavour.
* `tracedLive`: the live records of every class, with given M records.
* `BigintStepsHaveResults`: each Xbigint step has a result on its operands.

## Main statements

* `tracedBigintOutputsHonest_of_steps`: the traced records satisfy the hypothesis.
* `planFront_complete_of_run`: the front is complete on the run's traced Xbigint records.
-/

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open scoped ENNReal
open Interactive
open BinaryJoltQed.Full (InstructionSet)
open BinaryJoltQed.Spec.Full.Epoch1 (RecordTyping stepType censusCount)
open BinaryJoltQed.Piop.Integer (CatalogueClass planLayout planRecords planIntegerSystem
  integerLanguage bitQueryLanguage bitzFront bitzFrontProtocolSpec primeAbortProbability)
open Ext.Bigint (Call)

variable {I : InstructionSet} (typing : RecordTyping I) (prog : I.Program) {n : ℕ}
  (states : Fin (n + 1) → SailState)

/-- **The steps of a run that call `call`, in trace order.** A step is read from the state
before it. It counts when its record type is the Xbigint type of the call's flavour.

How to read it: `List.finRange n` lists the steps `0, ..., n - 1` in order. Rust groups the
run's port calls by flavour in that order.
`crates/binary-jolt-prover/src/prover/bigint.rs:405` (`place_calls`),
`crates/binary-jolt-prover/src/prover/bigint.rs:444` (the grouping loop) -/
def bigintSteps (call : Call) : List (Fin n) :=
  (List.finRange n).filter fun step =>
    decide (stepType typing prog (states step.castSucc) =
      some (.bigint (Ports.bigintFlavour call)))

/-- **The result that the tracer records for a step**: `Bigint.compute` on the operands in
the state before the step. It is zero where there is no result. An honest run has none such
(`BigintStepsHaveResults`).
`crates/binary-jolt-tracer/src/source_trace/bigint.rs::modular_result` -/
def bigintStepResult (call : Call) (state : SailState) : ℕ :=
  (Bigint.compute call (bigintStepOperands call state).1
    (bigintStepOperands call state).2).getD 0

/-- **The traced record of rank `rank` of a call.** It is packed from the `rank`-th step of the
call's flavour. Its operands are read from the state before that step, and its result is the
tracer's. Ranks past the last step get the record of zero operands; no live rank reads them.
`prover/bigint.rs::BigintRecords::place_calls` (`encode_outputs` in `place_calls`) -/
def tracedBigintRecords (call : Call) (rank : ℕ) : Bigint.RecordValues :=
  match (bigintSteps typing prog states call)[rank]? with
  | some step =>
    tracedBigintRecord call (bigintStepOperands call (states step.castSucc))
      (bigintStepResult call (states step.castSucc))
  | none => tracedBigintRecord call (0, 0) 0

/-- **The live records of every class**: the given M records, and the traced Xbigint records.
`crates/binary-jolt-prover/src/prover/bigint.rs::BigintRecords::place_calls` -/
def tracedLive
    (mRecords : (op : Integer.Records.MOpcode) → ℕ → (CatalogueClass.m op).Record) :
    (cls : CatalogueClass) → ℕ → cls.Record
  | .m op => mRecords op
  | .bigint call => tracedBigintRecords typing prog states call

/-- **Each Xbigint step of the run has a result.** A step whose record type is the Xbigint type
of a call's flavour has a result of that call on its operands.

As stated, `states` is any sequence of states, so the fact can fail: a state may list `INVMOD`
at its PC with a non-invertible operand. `bigintStepsHaveResults_of_admissibleRun` proves it for
an admissible run of `fullSet c` with `typing = fullTyping c`, whose listed instructions are
enabled and whose code lies in protected words.

Rust agrees: the tracer rejects a step without a result, so an honest trace has one.
`crates/binary-jolt-tracer/src/source_trace/bigint.rs::modular_result`
(`NonInvertibleBigint` in `modular_result`) -/
def BigintStepsHaveResults : Prop :=
  ∀ (call : Call) (step : Fin n),
    stepType typing prog (states step.castSucc) = some (.bigint (Ports.bigintFlavour call)) →
      (Bigint.compute call (bigintStepOperands call (states step.castSucc)).1
        (bigintStepOperands call (states step.castSucc)).2).isSome

/-- A step is listed for a call exactly when its record type is the call's flavour. -/
theorem mem_bigintSteps (call : Call) (step : Fin n) :
    step ∈ bigintSteps typing prog states call ↔
      stepType typing prog (states step.castSucc) = some (.bigint (Ports.bigintFlavour call)) := by
  simp [bigintSteps, List.mem_filter, List.mem_finRange]

/-- **Distinct ranks name distinct steps.** The steps of a call are listed without repeats. -/
theorem bigintSteps_getElem_injective (call : Call) {i j : ℕ}
    (hi : i < (bigintSteps typing prog states call).length)
    (hj : j < (bigintSteps typing prog states call).length)
    (same : (bigintSteps typing prog states call)[i] = (bigintSteps typing prog states call)[j]) :
    i = j := by
  have nodup : (bigintSteps typing prog states call).Nodup := (List.nodup_finRange n).filter _
  exact (nodup.getElem_inj_iff).mp same

/-- **The number of steps of a call is its census count**, the count of steps of the type of
the call's flavour. -/
theorem bigintSteps_length (call : Call) :
    (bigintSteps typing prog states call).length =
      censusCount typing prog states (.bigint (Ports.bigintFlavour call)) := by
  have nodup : (bigintSteps typing prog states call).Nodup := (List.nodup_finRange n).filter _
  rw [censusCount, ← List.toFinset_card_of_nodup nodup]
  congr 1
  ext step
  simp [mem_bigintSteps]

/-- **Under an exact census, the number of steps of a call is the header's live count** of the
call's flavour. `CensusExact` is the census of an honest run (`HonestRunsTo`).
`crates/binary-jolt-prover/src/family/counts.rs::FamilyCallCounts::declarations` -/
theorem CensusExact.bigintSteps_length {configuration : Bytecode.Configuration} {logT : ℕ}
    {header : BinaryJoltQed.Spec.Epoch1.Header configuration logT}
    (census : CensusExact header typing prog states) (call : Call) :
    (bigintSteps typing prog states call).length =
      header.records.liveCount (.bigint (Ports.bigintFlavour call)) := by
  exact (Composition.Full.bigintSteps_length typing prog states call).trans
    (census.exact _ rfl)

/-- **The traced record of a live rank is packed from its step.** The step has the type of the
call's flavour. If the call has result `result` on the operands before the step, the record is
the one Rust packs from those operands and that result. -/
theorem tracedBigintRecords_getElem (call : Call) {rank : ℕ}
    (hr : rank < (bigintSteps typing prog states call).length) (result : ℕ)
    (computed : Bigint.compute call
        (bigintStepOperands call (states (bigintSteps typing prog states call)[rank].castSucc)).1
        (bigintStepOperands call
          (states (bigintSteps typing prog states call)[rank].castSucc)).2 = some result) :
    tracedBigintRecords typing prog states call rank =
      tracedBigintRecord call
        (bigintStepOperands call (states (bigintSteps typing prog states call)[rank].castSucc))
        result := by
  simp only [tracedBigintRecords, List.getElem?_eq_getElem hr, bigintStepResult, computed,
    Option.getD_some]

/-- **The traced records satisfy `TracedBigintOutputsHonest`.** Take live counts no larger than
the number of steps of each call, and live Xbigint records that are the traced ones.

Why each premise is there:
* `hcounts` keeps each live rank on a step of the run.
* `hresults` makes the tracer's result the call's result.
* `hlive` says the live Xbigint records are the traced ones. -/
theorem tracedBigintOutputsHonest_of_steps (counts : CatalogueClass → ℕ)
    (live : (cls : CatalogueClass) → ℕ → cls.Record)
    (hcounts : ∀ call, counts (.bigint call) ≤ (bigintSteps typing prog states call).length)
    (hresults : BigintStepsHaveResults typing prog states)
    (hlive : ∀ call rank,
      live (.bigint call) rank = tracedBigintRecords typing prog states call rank) :
    TracedBigintOutputsHonest typing prog states counts live := by
  intro call rank hr
  have hlen : rank < (bigintSteps typing prog states call).length :=
    lt_of_lt_of_le hr (hcounts call)
  have typed := (mem_bigintSteps typing prog states call _).mp (List.getElem_mem hlen)
  obtain ⟨result, hres⟩ := Option.isSome_iff_exists.mp (hresults call _ typed)
  exact ⟨_, result, typed, hres, (hlive call rank).trans
    (tracedBigintRecords_getElem typing prog states call hlen result hres)⟩

/-- **Completeness of the front on the run's traced Xbigint records.** Take a run with an exact
census, live counts that are the header's, and the run's traced Xbigint records. The honest
prover's bit vector satisfies the layout's integer equations. The honest run is accepted with a
true bit query, except with the sampler's abort probability.

Why each premise is there:
* `census` is the census of an honest run (`HonestRunsTo`).
* `hcounts` says the plan's Xbigint counts are the header's live counts.
* `hresults` says each Xbigint step has a result (`BigintStepsHaveResults`). For an admissible
  run of the full set, `planFront_complete_of_admissibleRun` proves it from the run.
* `hencoded` says each live M record is Rust's honest M record of some source words.
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream`,
`crates/binary-jolt-prover/src/prover/bigint.rs::BigintRecords::place_calls` -/
theorem planFront_complete_of_run {configuration : Bytecode.Configuration} {logT : ℕ}
    {header : BinaryJoltQed.Spec.Epoch1.Header configuration logT}
    (census : CensusExact header typing prog states)
    (capacities counts : CatalogueClass → ℕ) (widenMask : ℕ)
    (hcounts : ∀ call, counts (.bigint call) =
      header.records.liveCount (.bigint (Ports.bigintFlavour call)))
    (hresults : BigintStepsHaveResults typing prog states)
    (mRecords : (op : Integer.Records.MOpcode) → ℕ → (CatalogueClass.m op).Record)
    (hencoded : ∀ (op : Integer.Records.MOpcode) (rank : ℕ), rank < counts (.m op) →
      ∃ a b, mRecords op rank = op.encode a b)
    (source : Integer.PrimeSource) :
    ((), (planLayout capacities widenMask).logicalVector
        (planRecords capacities counts (tracedLive typing prog states mRecords))) ∈
        integerLanguage (planIntegerSystem capacities widenMask) ∧
      (Choreo.oracleReduction
          (bitzFront (planIntegerSystem capacities widenMask) source)).completeness
        (.ofStateless ⟨Choreo.uniformDraw (bitzFrontProtocolSpec source
          (planIntegerSystem capacities widenMask))⟩)
        {input | input.1 ∈ integerLanguage (planIntegerSystem capacities widenMask)}
        {output | output.1 ∈
          bitQueryLanguage (planIntegerSystem capacities widenMask)}
        (primeAbortProbability source) := by
  exact planFront_complete_of_traced typing prog states capacities counts widenMask _
    (tracedBigintOutputsHonest_of_steps typing prog states counts _
      (fun call => (hcounts call).trans_le
        (CensusExact.bigintSteps_length typing prog states census call).symm.le)
      hresults (fun _ _ => rfl))
    hencoded source

end BinaryJoltQed.Piop.Composition.Full
