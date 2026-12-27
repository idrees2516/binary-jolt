import BinaryJoltQed.Piop.Composition.Full.Interface.Host.Slot.PrefixHandoff
import BinaryJoltQed.Piop.Composition.Full.Interface.Host.Slot.StateBatch
import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.PricedJoin
import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.JoinRows
import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.StageRows
import BinaryJoltQed.Piop.Router.Cycles.Proofs.Keeps

/-!
# The router steps as three schedule steps, at the stages where Rust runs them

The binary host's router steps are the step before the join, the configured cycle join and the
step after it (`BinaryHost.CycleJoin`). Rust runs them at `router.slots`, `router.cycles` and
`memory.read`, with five cycle stages between the join and the step after it (`JoinRows.lean`).
The scheduled host prices each stage by its own ledger rows. So it needs the three parts as
three schedule steps.

This file builds that host. The value passed on keeps the output of the step before the join and
the join's output (`JoinSlots`). Each part is certified at its own rows: the slot batch's rows,
the rows of `router.cycles` and those of the memory stream.

## Where the step after the join runs

The step after the join is the memory stream: the read batch, the image, the advice reduction
and `memory.value` (`BinaryHost.CycleJoin.StreamAfter`). Rust runs it as one call under the
stage mark `memory.read` (`crates/binary-jolt-verifier/src/verifier.rs:140`,
`crates/binary-jolt-verifier/src/verifier.rs:141`). So the host runs it as one step at
`memory.read`, priced by the rows of all four (`FullShape.memoryStreamRows`). The stages
`memory.image`, the advice reduction and `memory.value` are the empty step, so no stage runs a
batch of the stream a second time. The image and the advice reduction are extension stages, so
the extensions change too (`Schedule.Extensions.withJoinSteps`). The ledger split by stage for
this host puts the stream's rows on `memory.read` and none on the other three
(`FullShape.schedule_eq_streamSegments`).

Why dropping the image and advice extension steps loses no check: the memory stream's script
runs both. `MemoryStream.memoryStream` is the image step, then the advice step, then the value
stage, each under its gate, and `BinaryHost.CycleJoin.StreamAfter.after_eq` says that the step
after the join is the pair read batch followed by that script. This is Rust's order: inside
`memory::stream::verify`, `memory_image::verify::verify_stream` runs when the program is
committed and the role has no input, and `advice::reduction::verify_stream` runs when the chunk
has an advice binding and a genesis
(`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:57`, `:65`). The verifier
calls the two checks nowhere else, so running the extension steps as well would run them twice.

The five stages between the join and `memory.read` (the crossing weights, the Xbigint records,
the product reads, the coverage check and M's pointer certificate) stay separate stages. They
must carry the join's output claims and the port exit claims. Their certificates belong to those
stages.

The join's step uses that the configured join hands the committed data on unchanged
(`joinKeepsData`).

## Main definitions

* `Schedule.JoinSlots`: where the value passed on keeps the parts' outputs.
* `Schedule.JoinSlots.preStep`, `joinStep`, `afterStep`: the three parts as schedule steps.
* `Schedule.JoinSlots.slotStep`: the step at `router.slots`, the caller-supplied `d.link.pre` or
  the supplied rounds after a closing gather; the caller chooses the branch.
* `Schedule.HostBatches.withJoinSteps`: the host with the three parts at their stages.
* `Schedule.Extensions.withJoinSteps`: the extensions with the image and the advice reduction
  left to the step after the join.

## Main results

* `Schedule.joinKeepsData`: the configured join keeps the committed data.
* `Schedule.JoinSlots.preStep_checkedAt`, `joinStep_checkedAt`, `afterStep_checkedAt`: each
  part is certified at its own rows; the join's rows may charge more than the join's own errors
  (`checked_of_errors_le`).
* `Schedule.JoinSlots.slotStep_checkedAt`: the step at `router.slots` is certified at its rows
  with or without a closing gather (`Schedule.JoinSlots.SlotsSound`).
* `Schedule.SlotHandoff.StateBatch.joinSound`, `Schedule.JoinSlots.slotsSound_stateBatch`: with a
  closing gather and the slot batch read at the state after registration
  (`SlotHandoff.StateBatch`), the batch's soundness needs only that a true join input gives a
  true batch output (`StateBatch.JoinInputReadsBatch`).
* `Schedule.HostBatches.stageStep_withJoinSteps_streamRest`: the image, the advice reduction
  and `memory.value` run the empty step.
* `Schedule.HostBatches.withJoinSteps_checkedAt`: the host's three stages, certified at the
  ledger's rows of `router.slots`, `router.cycles` and the memory stream.
* `FullShape.streamAtRead_joinStages`: those rows are the rows of the three stages in the ledger
  split by stage for this host.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive
open Router.Slots (Checked)
open Spec.Full.Epoch1 (Shape)
open BinaryJoltQed.Piop.Binary (PortedClaims CycleStage DigitPointer checked_of_true)
open BinaryJoltQed.Piop.Keccak.Link (LocalLogsOf)
open Ledger.Full (FullShape KeccakShape lift)
open scoped ENNReal

namespace Schedule

variable {I : Type} {B : OracleBundle} {σ : Type}

/-- **The configured join hands the committed data on unchanged.** Every run of the join, at
every statement, data and transcript, returns the data it starts from
(`Router.Cycles.configuredProtocol_keeps`).
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` -/
theorem joinKeepsData (stage : CycleStage B) (data : B.Data) (statement : stage.Stmt)
    (tr : OracleTranscript stage.spec) : ((stage.join statement).eval data tr).2.2 = data :=
  Router.Cycles.configuredProtocol_keeps stage.phase stage.native stage.hosted statement data tr

/-- **Where the value passed on keeps the parts' outputs.** `setPre` stores the output of the
step before the join and `preOf` reads it. `setOut` stores the join's output and `outOf` reads it.

Why each law is there: the join reads its statement from the stored output of the step before
it, and the step after the join reads both. Storing the join's output keeps the earlier one. -/
structure JoinSlots (d : CycleJoinStage I B σ) where
  /-- The stored output of the step before the join. -/
  preOf : σ → d.link.Pre
  /-- Store the output of the step before the join. -/
  setPre : σ → d.link.Pre → σ
  /-- The stored output of the join. -/
  outOf : σ → d.stage.batch.Out
  /-- Store the output of the join. -/
  setOut : σ → d.stage.batch.Out → σ
  /-- Reading after storing gives the stored output. -/
  preOf_setPre : ∀ v u, preOf (setPre v u) = u
  /-- Reading after storing gives the stored output. -/
  outOf_setOut : ∀ v out, outOf (setOut v out) = out
  /-- Storing the join's output keeps the earlier one. -/
  preOf_setOut : ∀ v out, preOf (setOut v out) = preOf v

namespace JoinSlots

variable {d : CycleJoinStage I B σ} (r : JoinSlots d)

/-- **The step before the join, at `router.slots`.** It runs on the outer output and gather
draw read from the value, and stores its output.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` (the call of
`slots::verify_stream`) -/
def preStep : Step I B σ :=
  Step.ofScript d.preSpec
    (fun i v => d.link.pre (d.outerOf i v) (d.sigmaOf i v) (d.lambdasOf i v)) r.setPre

/-- **The configured join, at `router.cycles`.** It runs at the statement given by the stored
output of the step before it, and stores its output.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` (the call of
`cycle_batch`) -/
def joinStep : Step I B σ :=
  Step.ofScript d.stage.spec (fun _ v => d.stage.join (d.link.statement (r.preOf v))) r.setOut

/-- **The step after the join, at `memory.read`.** It reads both stored outputs and merges the
router steps' output into the value with the stage's `merge`. With a
`BinaryHost.CycleJoin.StreamAfter` it is the memory stream: the read batch, the image, the advice
reduction and `memory.value`.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` (the call of
`memory::stream::verify`) -/
def afterStep : Step I B σ :=
  Step.ofScript d.afterSpec (fun _ v => d.link.after (r.preOf v) (r.outOf v)) d.merge

/-- **The step at `router.slots`.** The caller chooses the branch. With `none` it runs the
caller-supplied step before the join, `d.link.pre` (`preStep`); it is the slot batch, which
draws its own lane pair and mix, only when `d.link.pre` is `openBatch`
(`SlotHandoff.PrefixHandoff.OpenShape`), and `PrefixHandoff.checked_open` certifies that case.
With `some h` it runs the supplied rounds `h.rounds` on the carried values, the case after a
closing registration has drawn the lane pair and the mix. Either way it stores its output with
`setPre`. Nothing here checks that the branch matches whether a gather closes the slot inputs.
The rounds are read at the value (`SlotHandoff.SlotRounds`): at the state after registration
for the batch read at a state (`StateBatch.roundsStep`).
`crates/binary-jolt-verifier/src/grinding/phase.rs::PhaseGroups::gather` -/
def slotStep : Option (SlotHandoff.SlotRounds d) → Step I B σ
  | none => r.preStep
  | some h => Step.ofScript (slotRoundsSpec h.exit) h.rounds r.setPre

end JoinSlots

/-- **The host with the three router steps at their stages.** The step before the join runs at
`router.slots` (`JoinSlots.slotStep`: the caller-supplied `d.link.pre` for `handoff = none`, or
the rounds that `handoff` supplies), the join at `router.cycles` and the step after it at
`memory.read`. The step after the join runs `memory.value` itself, so that stage is the empty
step. Every other step, the start value, the bytecode stage and the closing script are those of
`hb`.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
def HostBatches.withJoinSteps (hb : HostBatches I B σ) (d : CycleJoinStage I B σ)
    (r : JoinSlots d) (handoff : Option (SlotHandoff.SlotRounds d)) : HostBatches I B σ :=
  { hb with step := fun st =>
      if st = .routerSlots then r.slotStep handoff else
      if st = .routerCycles then r.joinStep else
      if st = .memoryRead then r.afterStep else
      if st = .memoryValue then Step.pass else hb.step st }

/-- **The extensions with the memory stream left to the step after the join.** The step after
the join runs the image and the advice reduction (`MemoryStream.memoryStream`), so those two
extension stages are the empty step. Every other extension is that of `ext`.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:57` (`memory.image`) and
`:65` (the advice reduction) -/
def Extensions.withJoinSteps (ext : Extensions I B σ) : Extensions I B σ := fun st =>
  if st = .memoryImage ∨ st = .adviceReduction then Step.pass else ext st

variable (hb : HostBatches I B σ) (d : CycleJoinStage I B σ) (r : JoinSlots d)
  (handoff : Option (SlotHandoff.SlotRounds d)) (ext : Extensions I B σ)

/-- **The schedule runs the step before the join at `router.slots`.** -/
theorem HostBatches.stageStep_withJoinSteps_routerSlots :
    stageStep (hb.withJoinSteps d r handoff) ext .routerSlots = r.slotStep handoff := by
  simp only [stageStep, Stage.isExtension, HostBatches.hostStep, HostBatches.withJoinSteps,
    Bool.false_eq_true, ite_false, ite_true]

/-- **The schedule runs the join at `router.cycles`.** -/
theorem HostBatches.stageStep_withJoinSteps_routerCycles :
    stageStep (hb.withJoinSteps d r handoff) ext .routerCycles = r.joinStep := by
  simp only [stageStep, Stage.isExtension, HostBatches.hostStep, HostBatches.withJoinSteps,
    Bool.false_eq_true, ite_false, ite_true, reduceCtorEq]

/-- **The schedule runs the step after the join at `memory.read`.** -/
theorem HostBatches.stageStep_withJoinSteps_memoryRead :
    stageStep (hb.withJoinSteps d r handoff) ext.withJoinSteps .memoryRead = r.afterStep := by
  simp only [stageStep, Stage.isExtension, HostBatches.hostStep, HostBatches.withJoinSteps,
    Bool.false_eq_true, ite_false, ite_true, reduceCtorEq]

/-- **The image, the advice reduction and `memory.value` run the empty step**, since the step
after the join runs them. -/
theorem HostBatches.stageStep_withJoinSteps_streamRest {st : Stage}
    (mem : st ∈ [Stage.memoryImage, .adviceReduction, .memoryValue]) :
    stageStep (hb.withJoinSteps d r handoff) ext.withJoinSteps st = Step.pass := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl <;>
    simp only [stageStep, Stage.isExtension, HostBatches.hostStep, HostBatches.withJoinSteps,
      Extensions.withJoinSteps, Bool.false_eq_true, ite_false, ite_true, reduceCtorEq,
      true_or, or_true]

/-- **Every other host stage is the original host's.** -/
theorem HostBatches.withJoinSteps_step_of_ne {st : Stage} (slots : st ≠ .routerSlots)
    (cycles : st ≠ .routerCycles) (read : st ≠ .memoryRead) (value : st ≠ .memoryValue) :
    (hb.withJoinSteps d r handoff).step st = hb.step st := by
  simp only [HostBatches.withJoinSteps, slots, cycles, read, value, ite_false]

/-- **Every other extension is the original one.** -/
theorem Extensions.withJoinSteps_of_ne {st : Stage} (image : st ≠ .memoryImage)
    (advice : st ≠ .adviceReduction) : ext.withJoinSteps st = ext st := by
  simp only [Extensions.withJoinSteps, image, advice, or_self, ite_false]

end Schedule

open Schedule (Step HostBatches JoinSlots joinKeepsData)

section Parts

variable {s : Shape} (admitted : s.IndexCompatible) {keccak : KeccakShape}
  (hlogs : LocalLogsOf keccak s.records) (mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors)
  (config : BinaryJoltQed.Piop.Memory.Read.ReadConfig) (sameT : config.logT = s.logT)
  {I σ : Type} {d : Schedule.CycleJoinStage I (committedBundle s) σ}
  (r : JoinSlots d)

/-- **The step before the join is certified at its rows.** It goes from `JoinStart` to a true
join input and true port exit claims at the stored output.

Why each premise is there:
* `exact`: the rows price the step exactly, so the rest's draws follow them.
* `hPre`: the step before the join is sound for the ported exit, at the errors of the rows.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` (the call of
`slots::verify_stream`) -/
theorem Schedule.JoinSlots.preStep_checkedAt
    (sent : d.link.Pre → PortedClaims
      (committedInventory admitted hlogs mirrors config sameT).providerCount)
    (reported : d.host.Joined → PortedClaims
      (committedInventory admitted hlogs mirrors config sameT).providerCount)
    (reported_after : ∀ u out (data : (committedBundle s).Data) tr,
      reported ((d.link.after u out).eval data tr).2.1 = sent u)
    (digits : DigitPointer (committedBundle s) d.view.logT) (data : (committedBundle s).Data)
    {outerOk : d.host.Outer → Prop} (rows : List Ledger.Full.Event)
    (exact : ExactlyPricedBy rows d.preSpec)
    (hPre : d.link.PreSound
      (d.link.portedExit (committedInventory admitted hlogs mirrors config sameT)
        sent reported reported_after) digits data outerOk (ledgerError rows d.preSpec))
    (i : I) :
    r.preStep.CheckedAt rows i data
      (fun v => JoinStart d.host digits data outerOk (d.outerOf i v) (d.sigmaOf i v)
        (d.lambdasOf i v))
      (fun v => d.stage.InputHolds (d.link.statement (r.preOf v)) data ∧
        PortExitHolds admitted hlogs mirrors config sameT (sent (r.preOf v)) data) :=
  Schedule.Step.checkedAt_ofScript _ _ r.setPre rows i data exact
    (fun v => d.link.pre_keeps (d.outerOf i v) (d.sigmaOf i v) (d.lambdasOf i v) data)
    (fun v => hPre (d.outerOf i v) (d.sigmaOf i v) (d.lambdasOf i v))
    fun v u h => by
      rw [r.preOf_setPre] at h
      exact ⟨h.1, (portedExit_holds_iff admitted hlogs mirrors config sameT d.link
        sent reported reported_after (sent u) data).2 h.2⟩

end Parts

section Join

variable {B : OracleBundle} {I σ : Type} {d : Schedule.CycleJoinStage I B σ} (r : JoinSlots d)

/-- **The join is certified at its rows.** It goes from a true join input to true join output
claims. Any fact `keep` on the stored output of the step before it is carried through.

Why each premise is there:
* `agree`, `contract`, `linkSound`: the configured join's own soundness.
* `priced`: the rows price the join exactly, at no less than its errors.
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` -/
theorem Schedule.JoinSlots.joinStep_checkedAt (linkError : ℝ≥0∞)
    (agree : d.stage.batch.TerminalAgrees)
    (contract : d.stage.native.OutputContract)
    (linkSound : Router.Cycles.LinkPhaseSound linkError d.stage.phase d.stage.native
      d.stage.hosted)
    (data : B.Data) (rows : List Ledger.Full.Event)
    (priced : CycleRowsPriceJoin d.stage linkError rows) (keep : d.link.Pre → Prop) (i : I) :
    r.joinStep.CheckedAt rows i data
      (fun v => d.stage.InputHolds (d.link.statement (r.preOf v)) data ∧ keep (r.preOf v))
      (fun v => d.stage.OutputHolds (r.outOf v) data ∧ keep (r.preOf v)) := by
  refine Schedule.Step.checkedAt_ofScript _ _ r.setOut rows i data priced.exact
    (mid := fun v out e => d.stage.OutputHolds out e ∧ keep (r.preOf v))
    (fun v => joinKeepsData d.stage data _) (fun v => ?_) fun v out h => by
      rwa [r.outOf_setOut, r.preOf_setOut] at h
  have sound := Router.Cycles.configured_round_by_round_sound d.stage.admitted
    ⟨B, d.stage.trace⟩ d.stage.Stmt d.stage.phase d.stage.native d.stage.hosted linkError agree
    contract linkSound
  rw [Choreo.rbrSoundness_iff_uniformDraw] at sound
  refine checked_of_errors_le ?_ priced.errors
  refine (Checked.of_sound (s := d.stage.join) sound id fun _ h => h).and ?_
  by_cases held : keep (r.preOf v)
  · exact checked_of_true held
  · exact Checked.impossible fun _ h => held h

/-- **The step after the join is certified at its rows.** It reports the join's output and the
port exit claims sent before the join. So its end claims hold when the stored ones do. It draws
at its rows but adds no error of its own.

Why each premise is there:
* `exact`: the rows price the step exactly, so the rest's draws follow them.
* `joined_merge`: the value passed on records the router steps' output.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` (the call of
`memory::stream::verify`) -/
theorem Schedule.JoinSlots.afterStep_checkedAt {C : Type} (sent : d.link.Pre → C)
    (reported : d.host.Joined → C)
    (reported_after : ∀ u out (data : B.Data) tr,
      reported ((d.link.after u out).eval data tr).2.1 = sent u)
    (holds : C → B.Data → Prop) (data : B.Data) (rows : List Ledger.Full.Event)
    (exact : ExactlyPricedBy rows d.afterSpec) (joined : σ → d.host.Joined)
    (joined_merge : ∀ v z, joined (d.merge v z) = z) (i : I) :
    r.afterStep.CheckedAt rows i data
      (fun v => d.stage.OutputHolds (r.outOf v) data ∧ holds (sent (r.preOf v)) data)
      (fun v => d.stage.OutputHolds (d.link.cycleOutput (joined v)) data ∧
        holds (reported (joined v)) data) := by
  refine Schedule.Step.checkedAt_ofScript _ _ d.merge rows i data exact
    (mid := fun _ z _ => d.stage.OutputHolds (d.link.cycleOutput z) data ∧
      holds (reported z) data)
    (fun v => d.link.after_keeps (r.preOf v) (r.outOf v) data) (fun v => ?_)
    fun v z h => by rwa [joined_merge] at h
  by_cases held : d.stage.OutputHolds (r.outOf v) data ∧ holds (sent (r.preOf v)) data
  · exact checked_of_true held
  · refine Checked.impossible fun tr h => held ?_
    rwa [d.link.after_output, reported_after] at h

end Join

section Host

variable {s : Shape} (admitted : s.IndexCompatible) {keccak : KeccakShape}
  (hlogs : LocalLogsOf keccak s.records) (mirrors : _root_.BinaryJoltQed.Full.Epoch1.Mirrors)
  (config : BinaryJoltQed.Piop.Memory.Read.ReadConfig) (sameT : config.logT = s.logT)
  {I σ : Type}

/-- **The part of the router steps' start condition that the gathers' sum carries**: if the
digits encode the view's pointers, with cycle zero at every dead record, then the prior term plus
the gather residual is zero. `JoinStart` is this part and the outer facts. With a closing gather,
the slot batch's lane pair tests the native slot claims only (`SlotHandoff.NativeClaimsHold`,
`SlotHandoff.BatchSound`). -/
def Schedule.CycleJoinStage.JoinGathered (d : Schedule.CycleJoinStage I (committedBundle s) σ)
    (digits : DigitPointer (committedBundle s) d.view.logT) (data : (committedBundle s).Data)
    (y : d.host.Outer) (sigma : Fin d.view.logRecords → Verifier.Transcript.F128)
    (lambdas : Fin 5 → Verifier.Transcript.F128) : Prop :=
  digits.Encodes data d.view.logRecords (d.view.pointer data) ∧
      (∀ record, d.view.live ≤ record → d.view.pointer data record = 0) →
    d.host.prior y sigma data +
      d.view.gatherResidual (d.host.endpoint y) sigma (d.host.values y) lambdas data = 0

/-- **The premise of the step at `router.slots`, for both kinds of shape**, and the condition
`start` from which that step is certified.

* `open`: no gather closes the slot inputs. The step is the caller-supplied `d.link.pre`, with the
  wire of the slot batch (`SlotBatchHasShape`), which draws its own lane pair and mix. Its 19
  draws are the 19 rows of `router.slots` (`routerSlotsRows_exactlyPricedBy`). The premise is the
  step's soundness from `JoinStart` at the errors of those rows, and the step starts from
  `JoinStart`.
* `closing`: a gather closes the slot inputs. The step is the 17 rounds of the slot batch read at
  the state after registration `keyOf i v`, on the lane pair and mix that it reads from the
  value (`StateBatch.roundsStep`). The premise is the soundness of that batch
  (`StateBatch.Sound`), with the rounds at the errors of the 17 rows of `router.slots`. The step
  starts from the batch's state after the carried lane pair and mix at the carried state: the
  closing registration, which draws them, must end there
  (`StateBatch.closingBlock_checkedAt`).

`crates/binary-jolt-verifier/src/grinding/phase.rs::PhaseGroups::gather`,
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream` -/
inductive Schedule.JoinSlots.SlotsSound (full : FullShape)
    (d : Schedule.CycleJoinStage I (committedBundle s) σ)
    (sent : d.link.Pre → PortedClaims
      (committedInventory admitted hlogs mirrors config sameT).providerCount)
    (reported : d.host.Joined → PortedClaims
      (committedInventory admitted hlogs mirrors config sameT).providerCount)
    (reported_after : ∀ u out (data : (committedBundle s).Data) tr,
      reported ((d.link.after u out).eval data tr).2.1 = sent u)
    (digits : DigitPointer (committedBundle s) d.view.logT) (data : (committedBundle s).Data)
    (outerOk : d.host.Outer → Prop) (i : I) :
    Option (Schedule.SlotHandoff.SlotRounds d) → (σ → Prop) → Prop
  /-- No gather closes the slot inputs. -/
  | «open» (shape : SlotBatchHasShape d) (noClosing : full.base.gathered = false)
      (hPre : d.link.PreSound
        (d.link.portedExit (committedInventory admitted hlogs mirrors config sameT)
          sent reported reported_after) digits data outerOk
        (ledgerError (FullShape.routerSlotsRows full) d.preSpec)) :
      Schedule.JoinSlots.SlotsSound full d sent reported reported_after digits data outerOk i
        none fun v => JoinStart d.host digits data outerOk (d.outerOf i v) (d.sigmaOf i v)
          (d.lambdasOf i v)
  /-- A gather closes the slot inputs. -/
  | closing {τ : Type} (q : Schedule.SlotHandoff.StateBatch d τ) (keyOf : I → σ → τ)
      (closing : full.base.gathered = true) {gathered native : τ → Prop}
      (sound : q.Sound data gathered native
        (fun u out => d.stage.InputHolds (d.link.statement u) out ∧
          (d.link.portedExit (committedInventory admitted hlogs mirrors config sameT)
            sent reported reported_after).Holds (sent u) out)
        (ledgerError (FullShape.routerSlotsRows full) (slotRoundsSpec q.exit))) :
      Schedule.JoinSlots.SlotsSound full d sent reported reported_after digits data outerOk i
        (some (q.slotRounds keyOf)) fun v =>
          sound.afterMix (keyOf i v) (q.lanesOf i v) (q.mixOf i v)

/-- **The step at `router.slots` is certified at the rows of that stage**, for both kinds of
shape: from the condition `start` that `slots` gives to a true join input and true port exit
claims at the stored output. -/
theorem Schedule.JoinSlots.slotStep_checkedAt (full : FullShape)
    {d : Schedule.CycleJoinStage I (committedBundle s) σ} (r : JoinSlots d)
    {handoff : Option (Schedule.SlotHandoff.SlotRounds d)}
    (sent : d.link.Pre → PortedClaims
      (committedInventory admitted hlogs mirrors config sameT).providerCount)
    (reported : d.host.Joined → PortedClaims
      (committedInventory admitted hlogs mirrors config sameT).providerCount)
    (reported_after : ∀ u out (data : (committedBundle s).Data) tr,
      reported ((d.link.after u out).eval data tr).2.1 = sent u)
    (digits : DigitPointer (committedBundle s) d.view.logT) (data : (committedBundle s).Data)
    {outerOk : d.host.Outer → Prop} (i : I) {start : σ → Prop}
    (slots : Schedule.JoinSlots.SlotsSound admitted hlogs mirrors config sameT full d sent
      reported reported_after digits data outerOk i handoff start) :
    (r.slotStep handoff).CheckedAt (FullShape.routerSlotsRows full) i data start
      (fun v => d.stage.InputHolds (d.link.statement (r.preOf v)) data ∧
        PortExitHolds admitted hlogs mirrors config sameT (sent (r.preOf v)) data) := by
  cases slots with
  | «open» shape noClosing hPre =>
    exact r.preStep_checkedAt admitted hlogs mirrors config sameT sent reported reported_after
      digits data _ (routerSlotsRows_exactlyPricedBy full shape noClosing) hPre i
  | closing q keyOf closing sound =>
    refine q.roundsStep_checkedAt keyOf r.setPre data (fun v u held => ?_) _ sound
      (routerSlotsRows_exactlyPricedBy_rounds full closing q.exit) i
    rw [r.preOf_setPre] at held
    exact ⟨held.1, (portedExit_holds_iff admitted hlogs mirrors config sameT d.link
      sent reported reported_after (sent u) data).2 held.2⟩

/-- **The host's three router stages, each certified at the ledger's rows of its stage.** The
host runs the step before the join at `router.slots`, the join at `router.cycles` and the step
after it at `memory.read`. The first two are certified at the rows of their stage, the third at
the rows of the memory stream (`FullShape.memoryStreamRows`), in the ledger's order
(`FullShape.schedule_eq_joinParts`). The image, the advice reduction and `memory.value` are the
empty step (`HostBatches.stageStep_withJoinSteps_streamRest`). These are the rows of the three
stages in the ledger split by stage for this host (`FullShape.streamAtRead_joinStages`,
`FullShape.schedule_eq_streamSegments`).

The step at `router.slots` is the branch that `handoff` selects (`JoinSlots.slotStep`). With
`none` it is the caller-supplied `d.link.pre`, certified from `JoinStart` by the premise `slots`
(`PrefixHandoff.checked_open` supplies it when `d.link.pre` is `openBatch`). With `some`, it is
the supplied 17 rounds after the lane pair and mix that the closing registration drew,
certified from the batch's state after those draws; with the registration stages it is
certified from the registrations' start condition at the slot section's rows
(`Schedule.HostBatches.withJoinSteps_closingBlock_checkedAt`).

How to read the conditions: the step at `router.slots` goes from `start` to a true join input
and true port exit claims. The join carries the port exit claims and gives true output claims.
The five cycle stages between `router.cycles` and `memory.read` (`FullShape.joinGapRows`) must
carry both. The step after the join then gives the router steps' output claims and the reported
port exit claims.

Why each premise is there:
* `slots`: the soundness of the slot batch at either kind of shape
  (`Schedule.JoinSlots.SlotsSound`).
* `agree`, `contract`, `linkSound`: the configured join's own soundness.
* `afterExact`: the ledger's rows price the part after the join exactly.
* `shape`, `link`: the join has the ledger's dimensions of `router.cycles`, and its link error is
  at most the link row's price. Then the ledger's rows of `router.cycles` price the join
  (`FullShape.routerCyclesRows_priceJoin`).
* `joined_merge`: the value passed on records the router steps' output.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem Schedule.HostBatches.withJoinSteps_checkedAt (full : FullShape)
    (hb : HostBatches I (committedBundle s) σ)
    (d : Schedule.CycleJoinStage I (committedBundle s) σ) (r : JoinSlots d)
    (handoff : Option (Schedule.SlotHandoff.SlotRounds d))
    (ext : Schedule.Extensions I (committedBundle s) σ)
    (sent : d.link.Pre → PortedClaims
      (committedInventory admitted hlogs mirrors config sameT).providerCount)
    (reported : d.host.Joined → PortedClaims
      (committedInventory admitted hlogs mirrors config sameT).providerCount)
    (reported_after : ∀ u out (data : (committedBundle s).Data) tr,
      reported ((d.link.after u out).eval data tr).2.1 = sent u)
    (linkError : ℝ≥0∞) (agree : d.stage.batch.TerminalAgrees)
    (contract : d.stage.native.OutputContract)
    (linkSound : Router.Cycles.LinkPhaseSound linkError d.stage.phase d.stage.native
      d.stage.hosted)
    (digits : DigitPointer (committedBundle s) d.view.logT) (data : (committedBundle s).Data)
    {outerOk : d.host.Outer → Prop} (i : I) {start : σ → Prop}
    (slots : Schedule.JoinSlots.SlotsSound admitted hlogs mirrors config sameT full d sent
      reported reported_after digits data outerOk i handoff start)
    (afterExact : ExactlyPricedBy (FullShape.memoryStreamRows full) d.afterSpec)
    (shape : CycleShapeMatch d.stage full)
    (link : linkError ≤ Ledger.nodeError (Ledger.phaseLoss full.linkGroups))
    (joined : σ → d.host.Joined) (joined_merge : ∀ v z, joined (d.merge v z) = z) :
    let held := PortExitHolds admitted hlogs mirrors config sameT
    let host := hb.withJoinSteps d r handoff
    (Schedule.stageStep host ext.withJoinSteps .routerSlots).CheckedAt
        (FullShape.routerSlotsRows full) i data start
        (fun v => d.stage.InputHolds (d.link.statement (r.preOf v)) data ∧
          held (sent (r.preOf v)) data) ∧
      (Schedule.stageStep host ext.withJoinSteps .routerCycles).CheckedAt
        (lift (FullShape.routerCyclesRows full)) i data
        (fun v => d.stage.InputHolds (d.link.statement (r.preOf v)) data ∧
          held (sent (r.preOf v)) data)
        (fun v => d.stage.OutputHolds (r.outOf v) data ∧ held (sent (r.preOf v)) data) ∧
      (Schedule.stageStep host ext.withJoinSteps .memoryRead).CheckedAt
        (FullShape.memoryStreamRows full) i data
        (fun v => d.stage.OutputHolds (r.outOf v) data ∧ held (sent (r.preOf v)) data)
        (fun v => d.stage.OutputHolds (d.link.cycleOutput (joined v)) data ∧
          held (reported (joined v)) data) := by
  intro held host
  rw [HostBatches.stageStep_withJoinSteps_routerSlots,
    HostBatches.stageStep_withJoinSteps_routerCycles,
    HostBatches.stageStep_withJoinSteps_memoryRead]
  exact ⟨r.slotStep_checkedAt admitted hlogs mirrors config sameT full sent reported
      reported_after digits data i slots,
    r.joinStep_checkedAt linkError agree contract linkSound data _
      (FullShape.routerCyclesRows_priceJoin d.stage full shape linkError link)
      (fun u => held (sent u) data) i,
    r.afterStep_checkedAt sent reported reported_after held data _ afterExact joined
      joined_merge i⟩

/-- **With a closing gather, the host's registration stages and its step at `router.slots` are
certified as one block at the slot section's rows**, from the registrations' start condition to a
true join input and true port exit claims at the stored output. This is the closing case of
`withJoinSteps_checkedAt` with the closing registration in front: the block starts where the
registrations start, not at the batch's state after the lane pair and the mix.

The statement gives the registration rows before the closing gather's, `preRows`, and certifies
the block for every certificate of `pre` at `preRows`.

Why each premise is there:
* `sound`: the slot batch read at a state is sound from its gathered part and its native part,
  with the rounds at the errors of the rows of `router.slots` (`StateBatch.batchSound`).
* `closing`, `phase`: a gather closes the slot inputs, at the ledger's closing phase.
* `g`, `regForm`: the host's registration stages run the registrations before the closing
  gather, `pre`, and then the closing gather, which stores the lane pair and the mix where the
  rounds read them, keys the value by the state after registration, leaves the native part as
  it was, and has its own bound on its coefficients at that state.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` (the
registrations, and line 251, the slot batch) -/
theorem Schedule.HostBatches.withJoinSteps_closingBlock_checkedAt (full : FullShape)
    (hb : HostBatches I (committedBundle s) σ)
    (d : Schedule.CycleJoinStage I (committedBundle s) σ) (r : JoinSlots d)
    {τ : Type} (q : Schedule.SlotHandoff.StateBatch d τ) (keyOf : I → σ → τ)
    (ext : Schedule.Extensions I (committedBundle s) σ)
    (sent : d.link.Pre → PortedClaims
      (committedInventory admitted hlogs mirrors config sameT).providerCount)
    (reported : d.host.Joined → PortedClaims
      (committedInventory admitted hlogs mirrors config sameT).providerCount)
    (reported_after : ∀ u out (data : (committedBundle s).Data) tr,
      reported ((d.link.after u out).eval data tr).2.1 = sent u)
    (data : (committedBundle s).Data) (i : I) {gathered native : τ → Prop}
    (sound : q.Sound data gathered native
      (fun u out => d.stage.InputHolds (d.link.statement u) out ∧
        (d.link.portedExit (committedInventory admitted hlogs mirrors config sameT)
          sent reported reported_after).Holds (sent u) out)
      (ledgerError (FullShape.routerSlotsRows full) (slotRoundsSpec q.exit)))
    (closing : full.base.gathered = true) {site : Ledger.Epoch1.Site}
    {guard : Ledger.Epoch1.Guard} {head : List Ledger.ChallengeGroup} {claims : ℕ}
    (phase : FullShape.closingPhase full = some (site, guard, head, claims))
    {gatherStart : σ → Prop}
    (g : q.ClosingGather keyOf i (Ledger.Epoch1.coordinates head + claims) gathered native
      gatherStart
      (Ledger.phaseLoss (head ++ Ledger.group (.linear (claims + 2)) 0)))
    (pre : Step I (committedBundle s) σ)
    (regForm : (stageStep (hb.withJoinSteps d r (some (q.slotRounds keyOf))) ext.withJoinSteps
          .mRegistration).andThen
        ((stageStep (hb.withJoinSteps d r (some (q.slotRounds keyOf))) ext.withJoinSteps
            .productRegistration).andThen
          (stageStep (hb.withJoinSteps d r (some (q.slotRounds keyOf))) ext.withJoinSteps
            .crossingValues)) =
      pre.andThen g.step) :
    ∃ preRows, FullShape.slotRegistrationRows full = preRows ++
        lift (Ledger.Epoch1.draw site guard (Ledger.Epoch1.gatherParts head claims true)) ∧
      ∀ {regStart : σ → Prop}, pre.CheckedAt preRows i data regStart gatherStart →
        (((stageStep (hb.withJoinSteps d r (some (q.slotRounds keyOf))) ext.withJoinSteps
              .mRegistration).andThen
            ((stageStep (hb.withJoinSteps d r (some (q.slotRounds keyOf))) ext.withJoinSteps
                .productRegistration).andThen
              (stageStep (hb.withJoinSteps d r (some (q.slotRounds keyOf))) ext.withJoinSteps
                .crossingValues))).andThen
          (stageStep (hb.withJoinSteps d r (some (q.slotRounds keyOf))) ext.withJoinSteps
            .routerSlots)).CheckedAt
          full.slotEvents i data regStart
          (fun v => d.stage.InputHolds (d.link.statement (r.preOf v)) data ∧
            PortExitHolds admitted hlogs mirrors config sameT (sent (r.preOf v)) data) := by
  obtain ⟨preRows, rowsEq, block⟩ := q.closingBlock_checkedAt full keyOf pre r.setPre
    (finish := fun v => d.stage.InputHolds (d.link.statement (r.preOf v)) data ∧
      PortExitHolds admitted hlogs mirrors config sameT (sent (r.preOf v)) data)
    (fun v u held => by
      rw [r.preOf_setPre] at held
      exact ⟨held.1, (portedExit_holds_iff admitted hlogs mirrors config sameT d.link
        sent reported reported_after (sent u) data).2 held.2⟩)
    sound closing phase g
  refine ⟨preRows, rowsEq, fun preChecked => ?_⟩
  rw [regForm, HostBatches.stageStep_withJoinSteps_routerSlots]
  exact block preChecked

/-! ### The step at `router.slots` with the epoch-1 prefix -/

section Prefix

variable {d : Schedule.CycleJoinStage I (committedBundle s) σ}
  (p : Schedule.SlotHandoff.PrefixHandoff d)
  (sent : d.link.Pre → PortedClaims
    (committedInventory admitted hlogs mirrors config sameT).providerCount)
  (reported : d.host.Joined → PortedClaims
    (committedInventory admitted hlogs mirrors config sameT).providerCount)
  (reported_after : ∀ u out (data : (committedBundle s).Data) tr,
    reported ((d.link.after u out).eval data tr).2.1 = sent u)
  (digits : DigitPointer (committedBundle s) d.view.logT) (data : (committedBundle s).Data)

/-- **The gathers' registered sum gives the join's gathered part.** At the outer output and the
gather draw, if the joint value of the handoff's gathers is their registered sum, then the prior
term plus the gather residual vanishes when the digits encode the pointers. Unproved here: it
ties the handoff's gathers to the binary host's prior term and residual, which the full
configuration leaves abstract.
`crates/binary-jolt-verifier/src/stages/engine/prefix.rs::reduce` (the gathers' values in the
claimed sum) -/
def Schedule.SlotHandoff.PrefixHandoff.GathersCarry : Prop :=
  ∀ y sigma lambdas,
    p.Gathered data y sigma lambdas → d.JoinGathered digits data y sigma lambdas

/-- **A true join input and true port exit claims give a true slot batch output.** At every stored
output `u`, if the join's input claims and the port exit claims hold, every batch output stored
as `u` is in the batch's output language. Unproved here: it ties the join's statement to the
stored batch output, which the full configuration leaves abstract (`BinaryHost.CycleJoin`).
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` -/
def Schedule.SlotHandoff.PrefixHandoff.JoinInputReadsBatch : Prop :=
  ∀ u data', d.stage.InputHolds (d.link.statement u) data' ∧
      (d.link.portedExit (committedInventory admitted hlogs mirrors config sameT)
        sent reported reported_after).Holds (sent u) data' →
    p.BatchOutputHolds u data'

/-- **A true join input and true port exit claims give a true output of the slot batch read at a
state.** At every stored output `u`, if the join's input claims and the port exit claims hold,
every batch output that some state stores as `u` is in the batch's output language at that
state's gathers. Unproved here: it ties the join's statement to the stored batch output, which
the full configuration leaves abstract (`BinaryHost.CycleJoin`). At the triple it is
`PrefixHandoff.JoinInputReadsBatch` (`batchOutputHolds_atTriple`).
`crates/binary-jolt-verifier/src/verifier/lanes.rs::RouterSession::read_cycles` -/
def Schedule.SlotHandoff.StateBatch.JoinInputReadsBatch {τ : Type}
    (q : Schedule.SlotHandoff.StateBatch d τ) : Prop :=
  ∀ u data', d.stage.InputHolds (d.link.statement u) data' ∧
      (d.link.portedExit (committedInventory admitted hlogs mirrors config sameT)
        sent reported reported_after).Holds (sent u) data' →
    q.BatchOutputHolds u data'

/-- **The slot batch read at a state is sound toward the join, with a closing gather**: from the
gathers' registered sum at the state and the native slot claims to a true join input and true
port exit claims, with the rounds at the errors of the rows of `router.slots`. This is the
premise `sound` of `SlotsSound.closing` and of `withJoinSteps_closingBlock_checkedAt`. The
gathered part is the registered sum at the state after registration, so no premise ties it to
the binary product's share: the later providers' steps carry the join's gathered part to it
(`CycleJoinStage.laterPeel_checkedAt`).

Why each premise is there:
* `closing`: a gather closes the slot inputs, so the rows are the 17 rounds.
* `reads`: a true join input gives a true batch output (`StateBatch.JoinInputReadsBatch`).
`crates/binary-jolt-verifier/src/bitz/bridge/slots/stream.rs::verify_stream` -/
def Schedule.SlotHandoff.StateBatch.joinSound {τ : Type}
    (q : Schedule.SlotHandoff.StateBatch d τ) (full : FullShape)
    (closing : full.base.gathered = true)
    (reads : q.JoinInputReadsBatch admitted hlogs mirrors config sameT sent reported
      reported_after) :
    q.Sound data (q.Gathered data) (q.NativeClaimsHold data)
      (fun u out => d.stage.InputHolds (d.link.statement u) out ∧
        (d.link.portedExit (committedInventory admitted hlogs mirrors config sameT)
          sent reported reported_after).Holds (sent u) out)
      (ledgerError (FullShape.routerSlotsRows full) (slotRoundsSpec q.exit)) :=
  q.batchSound (routerSlotsRows_errors_of_closing full closing) data reads

/-- **`SlotsSound` at the slot batch read at a state, with a closing gather.** The step at
`router.slots` is the rounds at the state after registration, on the carried lane pair and mix,
certified from the batch's state after them. The premise left is `reads` (`joinSound`).
`crates/binary-jolt-verifier/src/grinding/phase.rs::PhaseGroups::gather` -/
theorem Schedule.JoinSlots.slotsSound_stateBatch {τ : Type}
    (q : Schedule.SlotHandoff.StateBatch d τ) (keyOf : I → σ → τ) (full : FullShape)
    (closing : full.base.gathered = true) {outerOk : d.host.Outer → Prop} (i : I)
    (reads : q.JoinInputReadsBatch admitted hlogs mirrors config sameT sent reported
      reported_after) :
    Schedule.JoinSlots.SlotsSound admitted hlogs mirrors config sameT full d sent reported
      reported_after digits data outerOk i (some (q.slotRounds keyOf)) fun v =>
        (q.joinSound admitted hlogs mirrors config sameT sent reported reported_after data full
          closing reads).afterMix (keyOf i v) (q.lanesOf i v) (q.mixOf i v) :=
  .closing q keyOf closing _

end Prefix

end Host

/-- **The rows of the three router stages in the ledger split by stage for a host that runs the
memory stream at `memory.read`.** They are the rows at which
`Schedule.HostBatches.withJoinSteps_checkedAt` certifies the three steps: the slot batch's at
`router.slots`, the join's at `router.cycles` and the whole stream's at `memory.read`. So
segments with these rows and the three steps' wires meet the `rows` premise of
`FullShape.schedule_eq_streamSegments` at those stages. -/
theorem FullShape.streamAtRead_joinStages (full : FullShape) :
    FullShape.streamAtRead (FullShape.stageRows full) .routerSlots =
        FullShape.routerSlotsRows full ∧
      FullShape.streamAtRead (FullShape.stageRows full) .routerCycles =
        lift (FullShape.routerCyclesRows full) ∧
      FullShape.streamAtRead (FullShape.stageRows full) .memoryRead =
        FullShape.memoryStreamRows full :=
  ⟨FullShape.streamAtRead_of_ne _ (by decide) (by decide) (by decide) (by decide),
    FullShape.streamAtRead_of_ne _ (by decide) (by decide) (by decide) (by decide),
    FullShape.streamAtRead_stageRows_memoryRead full⟩

end BinaryJoltQed.Piop.Composition.Full
