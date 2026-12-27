import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Compose
import BinaryJoltQed.Piop.Composition.Full.Interface.Decomposition

/-!
# The scheduled wire as a chain of fixed segments

The scheduled verifier is a chain of steps, one per stage (`fullStep`). Each step is built from
four forms only: the empty stage, a fixed script, a named check, and sequencing
(`RawStep.Continues`). Only a fixed script adds moves, and its protocol spec is fixed before
any instance. So the wire of every step is a list of fixed protocol specs, run one after
another, followed by the rest (`RawStep.WireIs`).

This file shows that form for every step, and then for the whole wire. The full wire is the
segments of the body stages, in the order of the decomposition `hostSegments`, followed by the
closing script's wire (`fullWire_eq_appendAll_hostSegments`). The pricing lemmas of
`Interface/Offsets.lean` hold for protocols of that form.

## Main definitions

* `RawStep.WireIs`: the wire of a step is a given list of segments, then the rest.

## Main results

* `appendAll_append`: two lists of segments in turn are their concatenation.
* `RawStep.Continues.exists_wireIs`: every step that hands over has a list of segments.
* `Step.chain_map_wireIs`: a chain of steps has the concatenated segments.
* `fullWire_eq_appendAll`, `fullWire_eq_appendAll_hostSegments`: the full wire is the body's
  segments in stage order, then the closing wire.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction
open Spec.Full.Epoch1 (Shape)

/-- **Two lists of segments, run in turn, are their concatenation.** -/
theorem appendAll_append (ps qs : List OracleProtocolSpec) (rest : OracleProtocolSpec) :
    appendAll (ps ++ qs) rest = appendAll ps (appendAll qs rest) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [List.cons_append, appendAll, ih]

namespace Schedule

namespace RawStep

variable {I : Type} {B : OracleBundle} {σ : Type}

/-- **The wire of a step is the segments `ps`, then the rest.** For every rest wire `q`, the
step's wire runs the protocol specs of `ps` one after another and then `q`.

The segments do not depend on the path through earlier segments. So the pricing of each segment
can be checked on its own (`pricedBy_appendAll`). -/
def WireIs (a : RawStep I B σ) (ps : List OracleProtocolSpec) : Prop :=
  ∀ q, a.wire q = appendAll ps q

/-- The empty stage has no segment. -/
theorem wireIs_pass : (pass : RawStep I B σ).WireIs [] :=
  fun _ => rfl

/-- **A fixed script is one segment**: its own protocol spec. -/
theorem wireIs_ofScript {Y : Type} (p : OracleProtocolSpec) [Choreo.HasUniformChallenges p]
    (script : I → σ → Choreo .oracle (.base B) B Unit Unit Y p) (merge : σ → Y → σ) :
    (ofScript p script merge).WireIs [p] :=
  fun _ => rfl

/-- A named check adds no move, so it has no segment. -/
theorem wireIs_checkIf (on : Bool) (name : String) (ok : I → σ → Bool) :
    (checkIf on name ok : RawStep I B σ).WireIs [] :=
  fun _ => rfl

/-- **Two steps in sequence have the segments of the first, then those of the second.** -/
theorem WireIs.andThen {a b : RawStep I B σ} {ps qs : List OracleProtocolSpec}
    (first : a.WireIs ps) (second : b.WireIs qs) : (a.andThen b).WireIs (ps ++ qs) := by
  intro q
  change a.wire (b.wire q) = _
  rw [second q, first, appendAll_append]

/-- **Every step that hands over to the rest is a list of fixed segments, then the rest.** The
four forms of `Continues` give no segment, one segment, no segment, and the concatenation. -/
theorem Continues.exists_wireIs {a : RawStep I B σ} (h : a.Continues) :
    ∃ ps, a.WireIs ps := by
  induction h with
  | pass => exact ⟨[], wireIs_pass⟩
  | ofScript => exact ⟨_, wireIs_ofScript _ _ _⟩
  | checkIf => exact ⟨[], wireIs_checkIf _ _ _⟩
  | andThen _ _ first second =>
    obtain ⟨ps, hp⟩ := first
    obtain ⟨qs, hq⟩ := second
    exact ⟨ps ++ qs, hp.andThen hq⟩

end RawStep

namespace Step

variable {I : Type} {B : OracleBundle} {σ : Type}

/-- **Every step of the schedule is a list of fixed segments, then the rest.** -/
theorem exists_wireIs (a : Step I B σ) : ∃ ps, a.toRawStep.WireIs ps :=
  a.continues.exists_wireIs

/-- **A guarded step has its segments when it runs, and none otherwise.** -/
theorem wireIs_when (b : Bool) {a : Step I B σ} {ps : List OracleProtocolSpec}
    (h : a.toRawStep.WireIs ps) : (when b a).toRawStep.WireIs (if b then ps else []) := by
  cases b
  · exact RawStep.wireIs_pass
  · exact h

/-- **A chain of steps has the segments of its steps, in order.** The steps are `f x` for `x`
in the list `l`, and the step `f x` has the segments `segs x`. -/
theorem chain_map_wireIs {α : Type*} (l : List α) (f : α → Step I B σ)
    (segs : α → List OracleProtocolSpec) (h : ∀ x ∈ l, (f x).toRawStep.WireIs (segs x)) :
    (chain (l.map f)).toRawStep.WireIs (l.flatMap segs) := by
  induction l with
  | nil => exact RawStep.wireIs_pass
  | cons x xs ih =>
    rw [List.flatMap_cons]
    exact RawStep.WireIs.andThen (h x List.mem_cons_self)
      (ih fun y mem => h y (List.mem_cons_of_mem x mem))

end Step

end Schedule

open Schedule

variable {I : Type} {B : OracleBundle} {σ : Type}

/-- **The full wire is the segments of the body's stages, in stage order, then the closing
wire.** The function `segs` gives the segments of each body stage's guarded step.

Read `segs st` as the protocol specs that the stage `st` runs at the shape `s`, in order. A
stage that does not run has none. -/
theorem fullWire_eq_appendAll (facts : DerivedFacts) (s : Shape) (host : HostBatches I B σ)
    (ext : Extensions I B σ) (segs : Stage → List OracleProtocolSpec)
    (wire : ∀ st ∈ Stage.body, (guardedStep facts s host ext st).toRawStep.WireIs (segs st)) :
    fullWire facts s host ext = appendAll (Stage.body.flatMap segs) host.closeWire :=
  Step.chain_map_wireIs Stage.body _ segs wire host.closeWire

/-- **Every body stage has segments.** So the full wire always has the form of
`fullWire_eq_appendAll`. -/
theorem exists_stage_segments (facts : DerivedFacts) (s : Shape) (host : HostBatches I B σ)
    (ext : Extensions I B σ) :
    ∃ segs : Stage → List OracleProtocolSpec,
      ∀ st, (guardedStep facts s host ext st).toRawStep.WireIs (segs st) :=
  ⟨fun st => Classical.choose (guardedStep facts s host ext st).exists_wireIs,
    fun st => Classical.choose_spec (guardedStep facts s host ext st).exists_wireIs⟩

/-- **The body stages are the decomposition's segments without `finish`.** -/
theorem body_eq_hostSegments : Stage.body = hostSegments.dropLast.map HostSegment.stage := by
  decide

/-- **The full wire is the segments of the decomposition's stages, in its order, then the
closing wire.** The last segment of `hostSegments`, `finish`, is the closing script itself. -/
theorem fullWire_eq_appendAll_hostSegments (facts : DerivedFacts) (s : Shape)
    (host : HostBatches I B σ) (ext : Extensions I B σ) (segs : Stage → List OracleProtocolSpec)
    (wire : ∀ st ∈ Stage.body, (guardedStep facts s host ext st).toRawStep.WireIs (segs st)) :
    fullWire facts s host ext =
      appendAll (hostSegments.dropLast.flatMap fun e => segs e.stage) host.closeWire := by
  rw [fullWire_eq_appendAll facts s host ext segs wire, body_eq_hostSegments]
  simp only [List.flatMap_map]

end BinaryJoltQed.Piop.Composition.Full
