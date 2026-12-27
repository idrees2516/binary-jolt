import BinaryJoltQed.Piop.Composition.Full.Interface.TracedBigintRun
import BinaryJoltQed.Piop.Composition.Full.Defs.Typing
import BinaryJoltQed.Spec.Defs.PortIdFacts
import BinaryJoltQed.InstructionSet.Preservation
import BinaryJoltQed.InstructionSet.Sets.BigintLaws
import BinaryJoltQed.InstructionSet.Sets.KeccakLaws
import BinaryJoltQed.Machine.Run.Full.Defs

/-!
# Each Xbigint step of an admissible run has a result

An admissible run of `fullSet c` retires every step through the reference semantics of the word
that Sail fetches. A step whose record type is the class of an Xbigint flavour lists that call
at its PC. So the step retires through the call's execute clause, which retires only when the
call has a result: `MULMOD` always has one, and `INVMOD` has one when its operand is invertible.
This module proves `BigintStepsHaveResults` for such a run, with the typing `fullTyping c`.

The proof goes through machine states. Along the run, a machine state represents each Sail state
(`represents_of_admissibleRun`). On a represented state, the step is a successful machine step,
and the operands that the records read from Sail are the machine's operands
(`compute_bigintStepOperands`).

Two facts about the program enter, besides the run.
* Each listed instruction is enabled in the configuration. Rust's lowering refuses a disabled
  instruction (`crates/binary-jolt-arith/src/bytecode/lower.rs::Bytecode::source_row`).
* The listed code lies in protected words, which the run keeps. Without it, a run could overwrite
  an `INVMOD` word with an ordinary instruction, so the step at that PC would retire the new word
  while the census still counts an `INVMOD`.

Rust agrees: the tracer stops on an `INVMOD` operand with no inverse, so every traced step has a
result. `crates/binary-jolt-tracer/src/source_trace/bigint.rs::modular_result`

## Main statements

* `represents_of_admissibleRun`: machine states represent the states of an admissible run.
* `fullTyping_eq_bigint`: only an Xbigint call has the record type of its flavour.
* `compute_bigintStepOperands`: on agreeing states, the recorded call has the machine's result.
* `bigintStepsHaveResults_of_admissibleRun`: each Xbigint step of the run has a result.
* `planFront_complete_of_admissibleRun`: the front is complete on the traced Xbigint records of
  an admissible run.
-/

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open BinaryJoltQed.Rv64i (Window State)
open BinaryJoltQed.Bytecode (Configuration)
open BinaryJoltQed.Full (InstructionSet fullSet Member AdmissibleRun HaltSelector Bytes
  fullSet_lawful StateAgrees)
open BinaryJoltQed.Full.InstructionSet (Represents CodeProtected)
open BinaryJoltQed.Protocol.Tables (PublicRows)
open BinaryJoltQed.Spec.Full.Epoch1 (stepType rv64imTyping)
open BinaryJoltQed.Piop.Integer (CatalogueClass planLayout planRecords planIntegerSystem
  integerLanguage bitQueryLanguage bitzFront bitzFrontProtocolSpec primeAbortProbability)
open scoped ENNReal
open Interactive
open BinaryJoltQed.Ext (PortInWindow PortsInWindow ramView)
open Ext.Bigint (Call)

open private BinaryJoltQed.Full.Keccak.sailWord_eq_ramView from
  BinaryJoltQed.InstructionSet.Sets.KeccakLaws

variable {cfg : Configuration} {a b : ℕ} {prog : (fullSet cfg).Program} {image : Bytes}
  {w : Window (2 ^ a)} {pub : PublicRows a b} {halts : HaltSelector (fullSet cfg)}
  {panic : Bool} {isProtected : Fin (2 ^ a) → Prop} {n : ℕ} {states : Fin (n + 1) → SailState}

/-- **Machine states represent the states of an admissible run.** Each Sail state of the run
agrees with some machine state, and its memory still holds the listed code.

Why each premise is there:
* `enabled`: the laws of the set compare the machine step and Sail on enabled instructions.
* `policy`: the window's Zicclsm bit is the configuration's, as `Frame.ramWindow` sets it.
* `covered`: the run keeps the protected words, so it keeps the code bytes there.
`crates/binary-jolt-tracer/src/source_trace.rs::SourceTracerBackend::trace` -/
theorem represents_of_admissibleRun
    (run : AdmissibleRun (fullSet cfg) prog image w pub halts panic isProtected n states)
    (enabled : ∀ pc i, prog pc = some i → (fullSet cfg).Enabled cfg i)
    (policy : w.zicclsm = cfg.zicclsm) (covered : CodeProtected prog w isProtected)
    (m : Fin (n + 1)) : ∃ σ, Represents prog image w σ (states m) := by
  induction m using Fin.induction with
  | zero => exact ⟨_, run.initial⟩
  | succ m before =>
    obtain ⟨σ, represented⟩ := before
    obtain ⟨pc, i, atPc, aligned, listed, ordinary, access⟩ := run.fetches m
    obtain rfl : σ.pc = pc := Option.some.inj (represented.state.pc.symm.trans atPc)
    obtain ⟨τ, -, next, -⟩ := represented.of_retires (fullSet_lawful cfg) listed aligned
      (enabled _ _ listed) policy ordinary access covered (run.keeps m) (run.steps m)
    exact ⟨τ, next⟩

/-- A base instruction never needs an Xbigint record: its type is an M class, a crossing class
or none. -/
theorem rv64imTyping_ne_bigint (instruction : Rv64i.Instr) (state : SailState)
    (flavour : Fin 10) : rv64imTyping.recordType instruction state ≠ some (.bigint flavour) := by
  intro typed
  simp only [rv64imTyping] at typed
  split at typed
  · cases typed
  · obtain ⟨pair, -, found⟩ := Option.bind_eq_some_iff.mp typed
    have pairOf := List.find?_some found
    simp [Full.Epoch1.RecordType.straddlePair?] at pairOf

/-- **Only an Xbigint call has the record type of its flavour.** An instruction of `fullSet c`
whose type under `fullTyping c` is the class of the flavour of `call` is `call` itself, in the
Xbigint member. The flavour index determines the call (`Ports.bigintCall_bigintFlavour`).
`crates/binary-jolt-prover/src/family/counts.rs::FamilyCallCounts::declarations` -/
theorem fullTyping_eq_bigint {i : (fullSet cfg).Instr} {state : SailState} {call : Call}
    (typed : (fullTyping cfg).recordType i state = some (.bigint (Ports.bigintFlavour call))) :
    ∃ present, i = ⟨⟨.bigint, present⟩, call⟩ := by
  obtain ⟨⟨member, present⟩, j⟩ := i
  cases member with
  | base => exact (rv64imTyping_ne_bigint j state _ typed).elim
  | zbc =>
    change (if j.rd = 0 then none else some _) = _ at typed
    split at typed <;> cases typed
  | gf128 => cases typed
  | keccak => cases typed
  | bigint =>
    have same : Ports.bigintFlavour j = Ports.bigintFlavour call := by
      injection typed with typed
      injection typed
    have calls : j = call := (Ports.bigintCall_bigintFlavour j).symm.trans
      ((congrArg Ports.bigintCall same).trans (Ports.bigintCall_bigintFlavour call))
    subst calls
    exact ⟨present, rfl⟩

/-- On agreeing states, a port register in the window holds the same 256-bit integer in Sail and
in the machine. -/
theorem operand_eq_of_agrees {K : ℕ} {w : Window K} {σ : State K} {s : SailState}
    (agrees : StateAgrees w σ s) {r : Rv64i.Reg} (nonzero : r ≠ 0)
    (inWindow : PortInWindow w (σ.read r) 4) :
    Ext.Bigint.operand (Spec.sailRegister s) (BinaryJoltQed.Full.Keccak.sailWord s.mem) r =
      Ext.Bigint.operand σ.read (ramView w σ.ram) r := by
  have register : Spec.sailRegister s r = σ.read r := by
    simp only [Spec.sailRegister, nonzero, ↓reduceIte, agrees.regs r nonzero]
  have word (i : Fin 4) : BinaryJoltQed.Full.Keccak.sailWord s.mem
      (Ext.wordAddress (σ.read r) i) = ramView w σ.ram (Ext.wordAddress (σ.read r) i) := by
    obtain ⟨aligned, low, high⟩ := inWindow
    have := w.fits
    have address := Ext.toNat_wordAddress_of_lt (base := σ.read r) (i := i.val) (by omega)
    exact BinaryJoltQed.Full.Keccak.sailWord_eq_ramView agrees.ram (by omega) (by omega) (by omega)
  simp only [Ext.Bigint.operand, register, Ext.readWords, word]

/-- **On agreeing states, the recorded call has the machine's result.** Let the ports of `call`
lie in the window of the machine registers. The result that the records compute from the operands
read in Sail is the machine's result of the call.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::pack_outputs` -/
theorem compute_bigintStepOperands {K : ℕ} {w : Window K} {σ : State K} {s : SailState}
    (agrees : StateAgrees w σ s) {call : Call} (inWindow : PortsInWindow w σ.read call.ports) :
    Bigint.compute call (bigintStepOperands call s).1 (bigintStepOperands call s).2 =
      call.result σ.read (ramView w σ.ram) := by
  have x10 : PortInWindow w (σ.read 10) 4 := by
    cases call <;> exact inWindow ⟨10, 0, 4, .read⟩ (by simp [Ext.Bigint.Call.ports])
  cases call with
  | mulmod m =>
    have x11 : PortInWindow w (σ.read 11) 4 :=
      inWindow ⟨11, 0, 4, .read⟩ (by simp [Ext.Bigint.Call.ports])
    simp only [bigintStepOperands, Bigint.operands, Bigint.compute, Ext.Bigint.Call.result,
      operand_eq_of_agrees agrees (by decide) x10, operand_eq_of_agrees agrees (by decide) x11]
  | invmod m =>
    simp only [bigintStepOperands, Bigint.operands, Bigint.compute, Ext.Bigint.Call.result,
      operand_eq_of_agrees agrees (by decide) x10]

/-- **Each Xbigint step of an admissible run of `fullSet c` has a result.** Take the typing
`fullTyping c`. Each step whose record type is the class of the flavour of `call` has a result of
`call` on the operands that the records read before the step. This is `BigintStepsHaveResults`.

Why each premise is there:
* `run` is the run of the relation, `Full.AdmissibleRun`.
* `enabled`, `policy`, `covered`: the premises of `represents_of_admissibleRun`.

The step retires through the clause `Bigint.execute`, which retires only with a result. Rust's
tracer refuses an `INVMOD` operand with no inverse.
`crates/binary-jolt-tracer/src/source_trace/bigint.rs::modular_result` -/
theorem bigintStepsHaveResults_of_admissibleRun
    (run : AdmissibleRun (fullSet cfg) prog image w pub halts panic isProtected n states)
    (enabled : ∀ pc i, prog pc = some i → (fullSet cfg).Enabled cfg i)
    (policy : w.zicclsm = cfg.zicclsm) (covered : CodeProtected prog w isProtected) :
    BigintStepsHaveResults (fullTyping cfg) prog states := by
  intro call step typed
  obtain ⟨σ, represented⟩ :=
    represents_of_admissibleRun run enabled policy covered step.castSucc
  obtain ⟨pc, i, atPc, aligned, listed, ordinary, access⟩ := run.fetches step
  obtain rfl : σ.pc = pc := Option.some.inj (represented.state.pc.symm.trans atPc)
  have sailAtPc : Spec.sailPc (states step.castSucc) = some σ.pc := atPc
  simp only [stepType, sailAtPc, Option.bind_some, listed] at typed
  obtain ⟨present, rfl⟩ := fullTyping_eq_bigint typed
  obtain ⟨τ, executes, -, -⟩ := represented.of_retires (fullSet_lawful cfg) listed aligned
    (enabled _ _ listed) policy ordinary access covered (run.keeps step) (run.steps step)
  change BinaryJoltQed.Full.Bigint.exec w call σ = some τ at executes
  unfold BinaryJoltQed.Full.Bigint.exec at executes
  split at executes
  case isFalse => cases executes
  rename_i inWindow
  rw [compute_bigintStepOperands represented.state inWindow]
  obtain ⟨mem, stepped, -⟩ := Option.map_eq_some_iff.mp executes
  unfold Ext.Bigint.step at stepped
  split at stepped
  case isFalse => cases stepped
  obtain ⟨result, computed, -⟩ := Option.map_eq_some_iff.mp stepped
  rw [computed]
  rfl

/-- **Completeness of the front on the traced Xbigint records of an admissible run.** This is
`planFront_complete_of_run` at the full set and its typing, with the premise that each Xbigint
step has a result proved from the run (`bigintStepsHaveResults_of_admissibleRun`).

Why each premise is there:
* `run`, `enabled`, `policy`, `covered`: the run and the two facts about its program that give
  each Xbigint step a result.
* `census`, `hcounts`, `hencoded`: as in `planFront_complete_of_run`.
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream`,
`crates/binary-jolt-prover/src/prover/bigint.rs::BigintRecords::place_calls` -/
theorem planFront_complete_of_admissibleRun {configuration : Configuration} {logT : ℕ}
    {header : BinaryJoltQed.Spec.Epoch1.Header configuration logT}
    (run : AdmissibleRun (fullSet cfg) prog image w pub halts panic isProtected n states)
    (enabled : ∀ pc i, prog pc = some i → (fullSet cfg).Enabled cfg i)
    (policy : w.zicclsm = cfg.zicclsm) (covered : CodeProtected prog w isProtected)
    (census : CensusExact header (fullTyping cfg) prog states)
    (capacities counts : CatalogueClass → ℕ) (widenMask : ℕ)
    (hcounts : ∀ call, counts (.bigint call) =
      header.records.liveCount (.bigint (Ports.bigintFlavour call)))
    (mRecords : (op : Integer.Records.MOpcode) → ℕ → (CatalogueClass.m op).Record)
    (hencoded : ∀ (op : Integer.Records.MOpcode) (rank : ℕ), rank < counts (.m op) →
      ∃ a b, mRecords op rank = op.encode a b)
    (source : Integer.PrimeSource) :
    ((), (planLayout capacities widenMask).logicalVector
        (planRecords capacities counts (tracedLive (fullTyping cfg) prog states mRecords))) ∈
        integerLanguage (planIntegerSystem capacities widenMask) ∧
      (Choreo.oracleReduction
          (bitzFront (planIntegerSystem capacities widenMask) source)).completeness
        (.ofStateless ⟨Choreo.uniformDraw (bitzFrontProtocolSpec source
          (planIntegerSystem capacities widenMask))⟩)
        {input | input.1 ∈ integerLanguage (planIntegerSystem capacities widenMask)}
        {output | output.1 ∈
          bitQueryLanguage (planIntegerSystem capacities widenMask)}
        (primeAbortProbability source) :=
  planFront_complete_of_run (fullTyping cfg) prog states census capacities counts widenMask
    hcounts (bigintStepsHaveResults_of_admissibleRun run enabled policy covered) mRecords
    hencoded source

end BinaryJoltQed.Piop.Composition.Full
