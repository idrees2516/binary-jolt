import BinaryJoltQed.Piop.Binary.Proofs.OpenedExit
import BinaryJoltQed.Piop.Binary.Proofs.PortExit.Memory
import BinaryJoltQed.Piop.Memory.Value.Proofs.Pair

/-!
# The memory read batch followed by the value stage

Rust runs `memory.value` after `memory.read` and before `memory.bytecode`, the batch of the port
reduction. This file defines that segment for the pair read batch and proves it checked.

The read batch's output test is its output language. The value stage checks three of those
claims: `registersVal`, `ramVal` and `ramFinal`. Its certificate turns them into the value
stage's own output claims. The other read claims pass through unchanged, as a carried test.

## Main definitions

* `pairValueConfig`: the value stage's configuration on the read batch's data.
* `readValueInput`: the value stage's input, read from the read batch's output.
* `readThenValue`: the pair read batch, then the pair value stage on its output.
* `ReadValueOut`: the segment's output test.
* `ReadValueOutputFromCycles`: true cycle input claims give that output test.

## Main results

* `pairValue_keeps`: the pair value stage returns the data it starts from.
* `pairValue_checked`: the pair value stage is checked, with a carried test.
* `PortInventory.readThenValue_keeps`, `PortInventory.memoryHolds_checked_through_value`: the
  segment keeps its data and is checked from the memory equation.

The segment is the step `s` of `checked_ported_through_opening`: take `keeps` from
`readThenValue_keeps` and `memory` from `ReadValueOutputFromCycles`.

This segment differs from Rust in what the value stage reads. Rust runs `memory.image` and the
advice reduction between the two batches, and the value stage takes the image claim and the
advice evaluation as its genesis term
(`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:57`, `:65`, `:92`,
`:95`). `readThenValue` has neither
step and no genesis term. `BinaryHost.CycleJoin.StreamAfter` is the model that follows Rust: the
read batch, then `Composition.Full.MemoryStream.memoryStream`. No theorem relates the two.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Interaction OracleComp PFunctor FreeM Sumcheck
open BinaryJoltQed.Verifier BinaryJoltQed.Verifier.Transcript
open Memory.Read (ReadConfig ReadBits PairReads PairReadInput PairReadOutput PortPlan PortHooks
  pairPortProtocol pairOutputLanguage pairRoundError pairUniformChallenges portRamVal)
open Router.Slots (Checked bindPair pairErrors)
open Reduce.Cycles (TableView BatchShape ConfiguredInput)

attribute [local instance] pairUniformChallenges Memory.Value.pairValueUniformChallenges

section Config

/-- **The value stage's configuration on the read batch's data.** It has the read batch's trace
length, chunk widths, public rows and protected words. Its oracle data is the read batch's.

Why each parameter is there.
* `trace`: the native trace columns, read as field elements.
* `portCount`, `portWrite`: the port write tables. Epoch 1 takes them from the writers'
  committed records (`Memory.Value.ValueConfig.withRecords`).

`value/verify.rs::from_upstream_with_evaluators` -/
@[reducible]
def pairValueConfig (config : ReadConfig) (O : OracleBundle)
    (trace : O.Data → Fin (2 ^ config.logT) → Fin 256 → F128) (portCount : ℕ)
    (portWrite : Fin portCount → O.Data → Fin (2 ^ config.logKRam) → Fin 64 →
      Fin (2 ^ config.logT) → F128) : Memory.Value.ValueConfig where
  logT := config.logT
  widths := config.widths
  pub := config.pub
  protectedWords := config.protectedWords
  Oracle := O
  trace := trace
  portCount := portCount
  portWrite := portWrite

variable {config : ReadConfig} {O : OracleBundle}
  {trace : O.Data → Fin (2 ^ config.logT) → Fin 256 → F128} {portCount : ℕ}
  {portWrite : Fin portCount → O.Data → Fin (2 ^ config.logKRam) → Fin 64 →
    Fin (2 ^ config.logT) → F128}

/-- **The value stage's input, read from the read batch's output.** The three value claims are
the read batch's `registersVal`, `ramVal` and `ramFinal`. The points are its bit point $p$, its
address point $a_{\rm ram}$ and its cycle point $r_4$. The protection draw is its $\gamma_p$.

How to read it. The read batch's output point $p$ is its input point, the router's
$r_{\rm bit}$. Rust reads $p$ from the router point and checks it against the read batch's
final point.

`value/verify.rs::from_upstream_with_evaluators` -/
def readValueInput {plan : PortPlan} (out : PairReadOutput config plan) :
    Memory.Value.ValueInput (pairValueConfig config O trace portCount portWrite) where
  registersVal := out.1.values.registersVal
  ramVal := out.1.values.ramVal
  ramFinal := out.1.values.ramFinal
  aRam := out.1.aRam
  p := out.1.p
  r₄ := out.1.r₄
  γp := out.1.γp

end Config

section ValueStage

variable (vc : Memory.Value.ValueConfig) (high : Memory.Value.HighIncrementTable vc)

/-- **The pair value stage keeps its oracle data.** Every run returns the data it starts from,
even a run that fails its check.
`crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::verify_stream` -/
theorem pairValue_keeps (input : Memory.Value.ValueInput vc) (witness : vc.Oracle.Data)
    (transcript : OracleTranscript
      (Memory.Value.pairValueEvaluationProtocolSpec vc.logT vc.portCount)) :
    ((Memory.Value.pairProtocol vc high input).eval witness transcript).2.2 = witness :=
  (Memory.Value.pairProtocol_eval_keeps vc high input witness transcript).2.2

/-- **The pair value stage is checked, with a carried test.** If the value stage's input claims
are false, or the carried test `carried` is false, the stage passes its check with true output
claims and a true `carried` only on a bad draw.

How to read it. The state is the pair value input language and `carried`. The output test is
the pair value output language on the starting data, and `carried`. The stage keeps its data
(`pairValue_keeps`), so the starting data is the returned data.

Why `carried` is there. The segment carries the read claims that the value stage does not
check. A false carried test can never meet the output test, so it costs no error.

`crates/binary-jolt-verifier/src/stages/memory/value/verify.rs::verify_stream` -/
theorem pairValue_checked (input : Memory.Value.ValueInput vc) (data : vc.Oracle.Data)
    (carried : Prop) :
    Checked (Memory.Value.pairProtocol vc high input) data
      ((input, data) ∈ Memory.Value.pairInputLanguage vc high ∧ carried)
      (fun out _ => (out, data) ∈ Memory.Value.pairOutputLanguage vc high ∧ carried)
      (Memory.Value.pairValueRoundError vc.logT vc.portCount) := by
  by_cases holds : carried
  · have sound : (Choreo.oracleVerifier (Memory.Value.pairProtocol vc high)).rbrSoundness
        (Memory.Value.pairInputLanguage vc high) (Memory.Value.pairOutputLanguage vc high)
        (Memory.Value.pairValueRoundError vc.logT vc.portCount) :=
      Memory.Value.pairValue_round_by_round_sound true vc high
    rw [Choreo.rbrSoundness_iff_uniformDraw] at sound
    refine (Checked.of_sound (s := Memory.Value.pairProtocol vc high) (a := input) (d := data)
      (post := fun out _ => (out, data) ∈ Memory.Value.pairOutputLanguage vc high) sound id
      fun tr h => ?_).weaken (fun h => ⟨h, holds⟩) fun _ _ h => h.1
    have same : ((Memory.Value.pairProtocol vc high input).eval data tr).2 =
        (((Memory.Value.pairProtocol vc high input).eval data tr).2.1, data) :=
      Prod.ext rfl (pairValue_keeps vc high input data tr)
    rw [same]
    exact h
  · exact Checked.impossible fun _ h => holds h.2

end ValueStage

section Segment

variable (config : ReadConfig) {O : OracleBundle} (bitsOf : O.Data → ReadBits config)
  (trace : O.Data → Fin (2 ^ config.logT) → Fin 256 → F128) (portCount : ℕ)
  (portWrite : Fin portCount → O.Data → Fin (2 ^ config.logKRam) → Fin 64 →
    Fin (2 ^ config.logT) → F128)
  (plan : PortPlan) (hooks : PortHooks config O plan) (reads : PairReads config O)
  (high : Memory.Value.HighIncrementTable (pairValueConfig config O trace portCount portWrite))

/-- **The pair read batch, then the pair value stage.** Run the memory read batch on `input`.
Then run the value stage on the read batch's three value claims and its point. Return both
outputs.

How to read it. `bindPair s k` runs `s`, then `k` on its output, and returns the pair. The
value stage's input is `readValueInput`.

`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:45` (`memory.read`)
and `:87` (`memory.value`) -/
def readThenValue (input : PairReadInput config plan) :=
  bindPair (pairPortProtocol config O bitsOf plan hooks reads input) fun a =>
    Memory.Value.pairProtocol (pairValueConfig config O trace portCount portWrite) high
      (readValueInput a)

/-- **The segment's output test.** The value stage's output claims are true. And if the value
stage's input claims are true, the read batch's output claims are true.

How to read it. `a` is the read batch's output and `v` the value stage's. The second clause is
the test that the segment carries through the value stage. The value stage checks only its
three input claims. The other read claims are checked by later stages.

Why the second clause is an implication. The read batch's output language fixes every read
claim. The value stage turns its three input claims into its own output claims. So what remains
of the read claims is the read language, given the value input language. -/
def ReadValueOut (a : PairReadOutput config plan)
    (v : Memory.Value.ValueOutput (pairValueConfig config O trace portCount portWrite) ×
      Memory.Value.PairValues) (data : O.Data) : Prop :=
  (v, data) ∈ Memory.Value.pairOutputLanguage (pairValueConfig config O trace portCount portWrite)
      high ∧
    ((readValueInput (trace := trace) (portWrite := portWrite) a, data) ∈
        Memory.Value.pairInputLanguage (pairValueConfig config O trace portCount portWrite) high →
      (a, data) ∈ pairOutputLanguage config O bitsOf plan hooks reads)

/-- **True cycle input claims give the segment's output test.** This is the memory clause of
the cycle cover for the exit that runs the value stage between the read batch and the port
reduction.

How to read it. `x.1` is the segment's output inside the exit's output `x`: the read output
`x.1.1` and the value output `x.1.2`.

Why it is a named fact. The cycle reduction reads the read batch's `ram_ra` and the value
stage's `ram_ra` and `inc`. The other value outputs (`rd_wa`, `store`, the reflected value) and
read outputs (`rs1_ra`, `rs2_ra`, `rd_wa`, the pair tag and reflected values) are inputs of
`memory.bytecode`. There they are the bytecode batch's native targets. The port exit takes those
targets as a free parameter, and its certificate does not test them. The missing fact is a port
exit certificate whose state says these targets are the read and value claims, and are true.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::from_upstream`,
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::from_upstream` -/
def ReadValueOutputFromCycles {B : Type} {admitted : Verifier.Admitted}
    {view : TableView admitted O} {sh : BatchShape admitted}
    (project : (PairReadOutput config plan ×
      (Memory.Value.ValueOutput (pairValueConfig config O trace portCount portWrite) ×
        Memory.Value.PairValues)) × B → ConfiguredInput view sh) (data : O.Data) : Prop :=
  CyclesCoverExit project
    (fun x _ => ReadValueOut config bitsOf trace portCount portWrite plan hooks reads high x.1.1
      x.1.2 data) data

end Segment

namespace PortInventory

variable (config : ReadConfig) {O : OracleBundle} (bitsOf : O.Data → ReadBits config)
  (trace : O.Data → Fin (2 ^ config.logT) → Fin 256 → F128) (portCount : ℕ)
  (portWrite : Fin portCount → O.Data → Fin (2 ^ config.logKRam) → Fin 64 →
    Fin (2 ^ config.logT) → F128)
  (inventory : PortInventory O) (claims : PortedClaims inventory.providerCount) (data : O.Data)
  (reads : PairReads config O)
  (high : Memory.Value.HighIncrementTable (pairValueConfig config O trace portCount portWrite))

/-- **The read-then-value segment keeps its oracle data.** Both stages return the data they
start from, so the port reduction after them runs on the same data. -/
theorem readThenValue_keeps (input : PairReadInput config inventory.plan.toPortPlan) :
    ∀ tr, ((readThenValue config bitsOf trace portCount portWrite inventory.plan.toPortPlan
      (inventory.hooks claims.router) reads high input).eval data tr).2.2 = data :=
  bindPair_keeps (inventory.pairBatch_keeps config bitsOf claims data reads input)
    fun _ d tr => pairValue_keeps _ high _ d tr

/-- **The read-then-value segment checks the memory claim.** If the memory equation is false,
the segment passes every check with a true output test only on a bad draw. The output test is
`ReadValueOut`. Each challenge is priced as in `pairRoundError`, then `pairValueRoundError`.

How to read it. The read batch's certificate is `memoryHolds_checked`. Its output test, the
read language, is the value stage's state: the value input language and the carried test
"value input language gives the read language". The premises are those of
`memoryHolds_checked`.

`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
theorem memoryHolds_checked_through_value
    (opened : ∀ (k : Fin (2 ^ config.logKRam)) (bit : Fin 64) (cycle : Fin (2 ^ config.logT)),
      portRamVal config (inventory.hooks claims.router) (bitsOf data) data k bit cycle =
        Straddle.wordBits (inventory.ram data cycle.val k.val) bit.val)
    (cycles : ∀ id ∈ inventory.readerIds, ∀ record ∈ inventory.records id data,
      record.cycle < 2 ^ config.logT)
    (inRam : ∀ id ∈ inventory.readerIds, ∀ record ∈ inventory.records id data,
      record.InRam (2 ^ config.logKRam))
    (input : PairReadInput config inventory.plan.toPortPlan)
    (index : Fin (Memory.Read.memoryReads inventory.plan.toPortPlan))
    (entry : input.1.memory inventory.plan.toPortPlan index = claims.memory)
    (atPoint : (input.1.native inventory.plan.toPortPlan).p = claims.router.point) :
    Checked (readThenValue config bitsOf trace portCount portWrite inventory.plan.toPortPlan
        (inventory.hooks claims.router) reads high input) data (inventory.MemoryHolds claims data)
      (fun out _ => ReadValueOut config bitsOf trace portCount portWrite
        inventory.plan.toPortPlan (inventory.hooks claims.router) reads high out.1 out.2 data)
      (pairErrors (pairRoundError inventory.plan.toPortPlan config.logKRam config.logT)
        (Memory.Value.pairValueRoundError config.logT portCount)) :=
  Checked.bindPair_of_keeps
    (memoryHolds_checked config bitsOf inventory claims data reads opened cycles inRam input
      index entry atPoint)
    (inventory.pairBatch_keeps config bitsOf claims data reads input)
    fun a => (pairValue_checked _ high (readValueInput a) data
      ((readValueInput (trace := trace) (portWrite := portWrite) a, data) ∈
          Memory.Value.pairInputLanguage (pairValueConfig config O trace portCount portWrite) high →
        (a, data) ∈ pairOutputLanguage config O bitsOf inventory.plan.toPortPlan
          (inventory.hooks claims.router) reads)).weaken (fun h => h.2 h.1) fun _ _ h => h

end PortInventory

end BinaryJoltQed.Piop.Binary
