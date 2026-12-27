import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Compose

/-!
# Stages read along a map of instances

A stage serves every instance of some type. Sometimes a verifier for one kind of instance must be
compared with a verifier for another kind. Today's epoch-1 instance, for example, becomes a full
instance through `Instance.ofEpoch1`. This file reads a stage of the full verifier at the image
of a map `f : I' → I`. The result serves instances of type `I'`. This is the pullback along `f`.

The pullback changes no wire and no draw. It only feeds the instance through `f` before the stage
reads it. So the full verifier, read at `f i`, is the full verifier of the pulled-back host and
extensions, read at `i` (`fullRemaining_comap`).

## Main definitions

* `Step.comap`, `HostBatches.comap`, `Extensions.comap`: a stage, a host and the extensions,
  read along `f`.

## Main results

* `fullStep_comap`: the body of the pulled-back verifier is the pullback of the body.
* `fullWire_comap`: pulling back keeps the full wire.
* `fullRemaining_comap`: the full verifier at `f i` is the pulled-back verifier at `i`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Schedule

open Interactive Interaction
open Spec.Full.Epoch1 (Shape)

variable {I I' : Type} {B : OracleBundle} {σ : Type} (f : I' → I)

/-- **A stage read along the map `f`, with no law yet.** At the instance `i`, it runs the stage
at `f i`. The wire and the draws are those of the stage. -/
def RawStep.comap (a : RawStep I B σ) : RawStep I' B σ where
  wire := a.wire
  uniform := a.uniform
  run i := a.run (f i)

/-- **Reading along a map keeps the hand-over to the rest.** Each form of a step reads the
instance only inside its own moves. -/
theorem RawStep.Continues.comap {a : RawStep I B σ} (h : a.Continues) :
    (a.comap f).Continues := by
  induction h with
  | pass => exact .pass
  | ofScript p script merge => exact .ofScript p (fun i => script (f i)) merge
  | checkIf on name ok => exact .checkIf on name fun i => ok (f i)
  | andThen _ _ iha ihb => exact .andThen iha ihb

namespace Step

/-- **A stage read along the map `f`.** At the instance `i`, it runs the stage at `f i`. The wire
and the draws are those of the stage. -/
def comap (a : Step I B σ) : Step I' B σ :=
  { toRawStep := a.toRawStep.comap f, continues := a.continues.comap f }

/-- The empty stage pulls back to the empty stage. -/
theorem comap_pass : (pass : Step I B σ).comap f = pass :=
  rfl

/-- Pulling back two stages in sequence pulls back each of them. -/
theorem comap_andThen (a b : Step I B σ) :
    (a.andThen b).comap f = (a.comap f).andThen (b.comap f) :=
  rfl

/-- Pulling back a guarded stage guards the pulled-back stage by the same condition. -/
theorem comap_when (c : Bool) (a : Step I B σ) : (when c a).comap f = when c (a.comap f) := by
  cases c <;> rfl

/-- Pulling back a list of stages in sequence pulls back each of them. -/
theorem comap_chain (steps : List (Step I B σ)) :
    (chain steps).comap f = chain (steps.map (comap f)) := by
  induction steps with
  | nil => rfl
  | cons a rest ih =>
    rw [List.map_cons, chain, List.foldr_cons, ← chain, comap_andThen, ih]
    rfl

end Step

/-- **The port batch read along the map `f`.** Its statement map reads the instance `f i`. -/
def PortBatchStage.comap (d : PortBatchStage I B σ) : PortBatchStage I' B σ :=
  { d with stmtOf := fun i => d.stmtOf (f i) }

/-- **The `memory.bytecode` stage read along the map `f`.** -/
def BytecodeStage.comap : BytecodeStage I B σ → BytecodeStage I' B σ
  | .plain step => .plain (step.comap f)
  | .ports batch => .ports (batch.comap f)

/-- Reading the `memory.bytecode` stage along `f` reads its step along `f`. -/
theorem BytecodeStage.toStep_comap (b : BytecodeStage I B σ) :
    (b.comap f).toStep = b.toStep.comap f := by
  cases b <;> rfl

/-- **The host read along the map `f`.** Each host stage, the start value and the closing script
read the instance `f i`. The closing wire is unchanged. -/
def HostBatches.comap (host : HostBatches I B σ) : HostBatches I' B σ where
  start i := host.start (f i)
  bytecode := host.bytecode.comap f
  step st := (host.step st).comap f
  closeWire := host.closeWire
  closeUniform := host.closeUniform
  close i := host.close (f i)

/-- **The extensions read along the map `f`.** Each extension stage reads the instance `f i`. -/
def Extensions.comap (ext : Extensions I B σ) : Extensions I' B σ :=
  fun st => (ext st).comap f

/-- Each host stage of the pulled-back host is the pullback of the host stage. -/
theorem HostBatches.hostStep_comap (host : HostBatches I B σ) (st : Stage) :
    (host.comap f).hostStep st = (host.hostStep st).comap f := by
  cases st <;> first | rfl | exact host.bytecode.toStep_comap f

variable (facts : DerivedFacts) (s : Shape) (host : HostBatches I B σ) (ext : Extensions I B σ)

/-- **The body of the pulled-back verifier is the pullback of the body.** Each stage keeps its
condition, and an extension stage stays an extension stage. -/
theorem fullStep_comap :
    fullStep facts s (host.comap f) (Extensions.comap f ext) =
      (fullStep facts s host ext).comap f := by
  rw [fullStep, fullStep, Step.comap_chain, List.map_map]
  congr 1
  refine List.map_congr_left fun st _ => ?_
  simp only [Function.comp_apply, guardedStep, Step.comap_when, stageStep]
  cases st.isExtension
  · simp only [Bool.false_eq_true, ↓reduceIte, HostBatches.hostStep_comap]
  · rfl

/-- **Pulling back keeps the full wire.** -/
theorem fullWire_comap :
    fullWire facts s (host.comap f) (Extensions.comap f ext) = fullWire facts s host ext := by
  rw [fullWire, fullStep_comap]
  rfl

/-- A step equal to the pullback of another runs as that one at the image of the instance. -/
private theorem run_of_eq_comap {X : Step I B σ} {Y : Step I' B σ} (h : Y = X.comap f)
    {W : OracleProtocolSpec} (start : I → σ) (close : I → σ → Rest B W) :
    HEq (fun i => X.run (f i) (start (f i)) W (close (f i)))
      (fun i => Y.run i (start (f i)) W (close (f i))) := by
  subst h
  rfl

/-- **The full verifier at `f i` is the pulled-back verifier at `i`.** The two have the same wire
by `fullWire_comap`, so the agreement is an `HEq`. -/
theorem fullRemaining_comap :
    HEq (fun i => fullRemaining facts s host ext (f i))
      (fullRemaining facts s (host.comap f) (Extensions.comap f ext)) :=
  run_of_eq_comap f (fullStep_comap f facts s host ext) host.start host.close

end BinaryJoltQed.Piop.Composition.Full.Schedule
