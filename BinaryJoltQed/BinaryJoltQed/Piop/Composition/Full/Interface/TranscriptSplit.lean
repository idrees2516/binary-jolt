import BinaryJoltQed.Piop.Composition.Full.Interface.RunProjection
import BinaryJoltQed.Piop.Composition.Full.Interface.Offsets
import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Host
import BinaryJoltQed.Piop.Composition.Full.Interface.WireChain
import BinaryJoltQed.Piop.Composition.Full.Interface.HostReads

/-!
# Splitting a transcript of the scheduled verifier at its stages

The scheduled verifier runs its stages one after another. When its wire is the stages' own
wires appended in order, a transcript of it splits into one transcript per stage. ArkLib splits
one append (`Generic.Transcript.split`). This file iterates that split along a list of segments
(`splitAll`) and shows that it loses nothing (`splitAll_injective`).

A reading of the host (`HostReading`) then takes the split as its log. Its laws hold once the
cuts are ordered and the decoder starts at the host's start transcript
(`HostReading.ofChain_laws`).

## The wire of the scheduled host

The wire of the scheduled host is the stages' wires appended in order, then the closing script
(`fullWireChains`). Each stage calls the rest on every branch (`RawStep.Continues`), so each
stage's wire is its own fixed segments followed by the rest (`WireChain.lean`).

## Main definitions

* `splitAll`: the moves of each segment of a transcript of segments appended in order.
* `stageWires`: the wire of each stage of the body, alone.
* `FullWireChains`: the full wire is the stages' wires appended in order.
* `HostReading.ofChain`: the reading whose log is the split at the stages.
* `scheduledCut`: the stages of the host's step at each position.
* `startingDecode`: a decoder that starts at the host's start transcript.

## Main results

* `splitAll_specs`, `splitAll_injective`: the split has one entry per segment and loses nothing.
* `HostReading.ofChain_laws`: the reading obeys its laws.
* `fullWireChains`: the full wire is its stages' wires appended in order.
* `scheduledReading_laws`: the same for the scheduled host.
* `scheduledCut_gap_addon`: only add-on stages lie between two steps.
* `scheduledCut_laws`: the reading at `scheduledCut` obeys its laws.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor
open Spec.Full.Epoch1 (Shape)
open Schedule

/-- **Split a transcript of segments run one after another.** The result lists the moves of
each segment in order, with the transcript of the rest. Each step is ArkLib's split of one
append. -/
def splitAll : (ps : List OracleProtocolSpec) → (rest : OracleProtocolSpec) →
    OracleTranscript (appendAll ps rest) → List StageMoves × OracleTranscript rest
  | [], _, tr => ([], tr)
  | p :: ps, rest, tr =>
    let st := Generic.Transcript.split p (fun _ => appendAll ps rest) tr
    (⟨p, st.1⟩ :: (splitAll ps rest st.2).1, (splitAll ps rest st.2).2)

/-- **The split has one entry per segment**, with the segment's protocol spec. -/
theorem splitAll_specs : ∀ (ps : List OracleProtocolSpec) (rest : OracleProtocolSpec)
    (tr : OracleTranscript (appendAll ps rest)), (splitAll ps rest tr).1.map Sigma.fst = ps
  | [], _, _ => rfl
  | p :: ps, rest, tr => by
    simp only [splitAll, List.map_cons, splitAll_specs ps rest]

/-- **The split loses nothing.** Two transcripts with the same split are equal. -/
theorem splitAll_injective : ∀ (ps : List OracleProtocolSpec) (rest : OracleProtocolSpec),
    Function.Injective (splitAll ps rest)
  | [], _, _, _, h => congrArg Prod.snd h
  | p :: ps, rest, tr, tr', h => by
    simp only [splitAll, Prod.mk.injEq, List.cons.injEq, Sigma.mk.inj_iff, heq_eq_eq,
      true_and] at h
    obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
    have h₄ := splitAll_injective ps rest (Prod.ext h₂ h₃)
    have e : Generic.Transcript.split p (fun _ => appendAll ps rest) tr =
        Generic.Transcript.split p (fun _ => appendAll ps rest) tr' :=
      Sigma.ext h₁ (heq_of_eq h₄)
    exact (Generic.Transcript.append_split p _ tr).symm.trans
      ((congrArg (fun st => Generic.Transcript.append p (fun _ => appendAll ps rest) st.1 st.2)
        e).trans (Generic.Transcript.append_split p _ tr'))

/-- **The length of the split** is the number of segments. -/
theorem splitAll_length (ps : List OracleProtocolSpec) (rest : OracleProtocolSpec)
    (tr : OracleTranscript (appendAll ps rest)) : (splitAll ps rest tr).1.length = ps.length := by
  simpa using congrArg List.length (splitAll_specs ps rest tr)

namespace HostReading

/-- **The reading whose log splits the wire at its stages.** The wire of the host `H` at the
shape `s` is the segments `ws s` appended in order, then the closing script `close s`. The log
of a transcript is the moves of each segment, then the moves of the closing script. The cuts,
the decoder and the exposed values are given. -/
def ofChain (H : Host) (ws : Shape → List OracleProtocolSpec)
    (close : Shape → OracleProtocolSpec)
    (chains : ∀ s, H.wire s = appendAll (ws s) (close s)) (cut : HostPosition → ℕ × ℕ)
    (decode : (s : Shape) → PublicStatement s → List StageMoves → H.Transcript s)
    (expose : (s : Shape) → (p : HostPosition) → List StageMoves → H.Draws s p) :
    HostReading H where
  log s tr :=
    (splitAll (ws s) (close s) (cast (congrArg OracleTranscript (chains s)) tr)).1 ++
      [⟨close s,
        (splitAll (ws s) (close s) (cast (congrArg OracleTranscript (chains s)) tr)).2⟩]
  cut := cut
  decode := decode
  expose := expose

variable {H : Host} {ws : Shape → List OracleProtocolSpec}
  {close : Shape → OracleProtocolSpec}
  {chains : ∀ s, H.wire s = appendAll (ws s) (close s)} {cut : HostPosition → ℕ × ℕ}
  {decode : (s : Shape) → PublicStatement s → List StageMoves → H.Transcript s}
  {expose : (s : Shape) → (p : HostPosition) → List StageMoves → H.Draws s p}

/-- **The log lists the segments, then the closing script.** -/
theorem ofChain_specs (s : Shape) (tr : OracleTranscript (H.wire s)) :
    ((ofChain H ws close chains cut decode expose).log s tr).map Sigma.fst =
      ws s ++ [close s] := by
  simp only [ofChain, List.map_append, splitAll_specs, List.map_cons, List.map_nil]

/-- **The log of the reading loses nothing.** -/
theorem ofChain_log_injective (s : Shape) :
    Function.Injective ((ofChain H ws close chains cut decode expose).log s) := by
  intro tr tr' h
  simp only [ofChain] at h
  obtain ⟨h₁, h₂⟩ := List.append_inj' h rfl
  simp only [List.cons.injEq, Sigma.mk.inj_iff, heq_eq_eq, true_and, and_true] at h₂
  exact (cast_inj _).1 (splitAll_injective _ _ (Prod.ext h₁ h₂))

/-- **The reading obeys its laws** when its cuts do and its decoder starts right.

* `cut_le` keeps every step inside the segments and the closing script.
* `cut_mono` and `chain` order the steps as `HostReading.Laws` asks.
* `start` says that every transcript of the segments before the first step decodes to the
  host's start transcript. -/
theorem ofChain_laws
    (cut_le : ∀ s p, (cut p).2 ≤ (ws s).length + 1)
    (cut_mono : ∀ p, (cut p).1 ≤ (cut p).2)
    (chain : ∀ p q, p.next? = some q → (cut p).2 ≤ (cut q).1)
    (start : ∀ s i (l : List StageMoves),
      l.map Sigma.fst = (ws s ++ [close s]).take (cut .beforeOuter).1 →
        decode s i l = H.start s i) :
    (ofChain H ws close chains cut decode expose).Laws where
  log_injective := ofChain_log_injective
  cut_le_length s tr p := by
    have := congrArg List.length (ofChain_specs (chains := chains) (cut := cut)
      (decode := decode) (expose := expose) s tr)
    simp only [List.length_map, List.length_append, List.length_singleton] at this
    exact this ▸ cut_le s p
  start s i tr := start s i _ (by rw [List.map_take, ofChain_specs]; rfl)
  cut_mono := cut_mono
  chain := chain

end HostReading

/-! ### The scheduled host -/

variable {I : Type} {B : OracleBundle} {τ : Type}

/-- **The wire of each stage of the body, alone**, at the shape `s`, in table order. A stage
whose condition fails has the empty wire. -/
def stageWires (facts : DerivedFacts) (s : Shape) (host : HostBatches I B τ)
    (ext : Extensions I B τ) : List OracleProtocolSpec :=
  Stage.body.map fun st => (guardedStep facts s host ext st).wire OracleProtocolSpec.done

/-- **The full wire is its stages run one after another**, then the closing script. Each
stage calls the rest on every branch (`RawStep.Continues`), so its wire is its own wire followed
by the rest. `fullWireChains` proves this equation. -/
def FullWireChains (facts : DerivedFacts) (s : Shape) (host : HostBatches I B τ)
    (ext : Extensions I B τ) : Prop :=
  fullWire facts s host ext = appendAll (stageWires facts s host ext) host.closeWire

/-- **A list of segments that ends, run before a rest, is the segments then the rest.** The
left side closes the segments `ps` with `done` and appends `rest` after them. -/
theorem appendAll_done_append (ps : List OracleProtocolSpec) (rest : OracleProtocolSpec) :
    (appendAll ps OracleProtocolSpec.done).append (fun _ => rest) = appendAll ps rest := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [appendAll]
    rw [PFunctor.FreeM.append_assoc]
    exact congrArg (PFunctor.FreeM.append p) (funext fun _ => ih)

/-- **Blocks of segments run in turn are all their segments in turn.** Each `x` in `l` is a
block: its segments `segs x`, closed by `done`. -/
theorem appendAll_map_closed {α : Type*} (l : List α) (segs : α → List OracleProtocolSpec)
    (rest : OracleProtocolSpec) :
    appendAll (l.map fun x => appendAll (segs x) OracleProtocolSpec.done) rest =
      appendAll (l.flatMap segs) rest := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.flatMap_cons, appendAll, ih]
    rw [appendAll_append, appendAll_done_append]

/-- **The full wire is its stages' wires appended in order**, then the closing script. Each body
stage's wire is its fixed segments (`exists_stage_segments`). The full wire is all of them in
turn (`fullWire_eq_appendAll`).
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem fullWireChains (facts : DerivedFacts) (s : Shape) (host : HostBatches I B τ)
    (ext : Extensions I B τ) : FullWireChains facts s host ext := by
  obtain ⟨segs, wire⟩ := exists_stage_segments facts s host ext
  have stages : stageWires facts s host ext =
      Stage.body.map fun st => appendAll (segs st) OracleProtocolSpec.done :=
    List.map_congr_left fun st _ => wire st _
  rw [FullWireChains, stages, appendAll_map_closed,
    fullWire_eq_appendAll facts s host ext segs fun st _ => wire st]

variable (H : Host) (σ : Shape → Type) (facts : Shape → DerivedFacts)
  (batches : ∀ s, HostBatches (H.Route s × H.Instance s) (H.Bundle s) (σ s))
  (ext : ∀ s, Extensions (H.Route s × H.Instance s) (H.Bundle s) (σ s))
  (hostFree : ∀ s, (batches s).RouteFree) (extFree : ∀ s st, (ext s st).RouteFree)

/-- **The reading of the scheduled host at its stages.** The log of a transcript is the moves
of each stage of the body, then of the closing script. The cuts, the decoder and the exposed
values are given. The split uses `fullWireChains`. -/
def scheduledReading (cut : HostPosition → ℕ × ℕ)
    (decode : (s : Shape) → PublicStatement s → List StageMoves → H.Transcript s)
    (expose : (s : Shape) → (p : HostPosition) → List StageMoves → H.Draws s p) :
    HostReading (H.scheduled σ facts batches ext hostFree extFree) :=
  HostReading.ofChain _ (fun s => stageWires (facts s) s (batches s) (ext s))
    (fun s => (batches s).closeWire) (fun s => fullWireChains (facts s) s (batches s) (ext s)) cut
    decode expose

/-- **The reading of the scheduled host obeys its laws** when its cuts are ordered inside the
stage table and every transcript of the stages before the first step decodes to the start
transcript. The stage table has one entry per stage of the body, then the closing script. -/
theorem scheduledReading_laws (cut : HostPosition → ℕ × ℕ)
    (decode : (s : Shape) → PublicStatement s → List StageMoves → H.Transcript s)
    (expose : (s : Shape) → (p : HostPosition) → List StageMoves → H.Draws s p)
    (cut_le : ∀ p, (cut p).2 ≤ Stage.body.length + 1)
    (cut_mono : ∀ p, (cut p).1 ≤ (cut p).2)
    (chain : ∀ p q, p.next? = some q → (cut p).2 ≤ (cut q).1)
    (start : ∀ s i (l : List StageMoves),
      l.map Sigma.fst =
          (stageWires (facts s) s (batches s) (ext s) ++ [(batches s).closeWire]).take
            (cut .beforeOuter).1 →
        decode s i l = H.start s i) :
    (scheduledReading H σ facts batches ext hostFree extFree cut decode expose).Laws :=
  HostReading.ofChain_laws (fun s p => by simpa [stageWires] using cut_le p) cut_mono chain start

/-! ### Where the host's steps lie -/

/-- **The stages of the host's step at each position.** The step at `p` covers the body stages
from `(scheduledCut p).1` up to, but not including, `(scheduledCut p).2`. Indices count the body
stages in table order, as in `hostSegments`.

* A step starts at the first host stage after the add-on stages before it.
* The step at an exchange position ends at the anchor of its exchanges.
* The step at `outer` or `reduce` ends after the stage where the place sits.

So every stage between two steps is an add-on stage (`scheduledCut_gap_addon`). -/
def scheduledCut : HostPosition → ℕ × ℕ
  | .beforeOuter => (0, 2)
  | .outer => (6, 7)
  | .beforeSlots => (7, 8)
  | .afterCycles => (9, 13)
  | .bytecode => (15, 22)
  | .reduce => (24, 28)

/-- **The step at an exchange position ends at its anchor.** The exchanges there read the
host's draws exposed by the stages before the anchor. -/
theorem scheduledCut_exchange_end (p : ExchangePosition) :
    (scheduledCut p.hostPosition).2 = p.segmentIndex := by
  cases p <;> rfl

/-- **The steps at `outer` and `reduce` are the stage where the place sits**, through its end.
The step at `reduce` also runs the host stages after the last exchange. -/
theorem scheduledCut_host_end :
    (scheduledCut .outer).2 = HostPosition.outer.segmentIndex + 1 ∧
      (scheduledCut .reduce).2 = HostPosition.reduce.segmentIndex + 1 :=
  ⟨rfl, rfl⟩

/-- **The stages between two steps are add-on stages.** Between the end of the step at `p` and
the start of the next step at `q`, every segment of `hostSegments` belongs to the add-ons. -/
theorem scheduledCut_gap_addon (p q : HostPosition) (next : p.next? = some q) :
    ((hostSegments.drop (scheduledCut p).2).take
      ((scheduledCut q).1 - (scheduledCut p).2)).all (·.part.isAddon) = true := by
  cases p <;> cases q <;> simp [HostPosition.next?] at next <;> decide

/-- **The steps lie inside the stage table and in order.** -/
theorem scheduledCut_ordered :
    (∀ p, (scheduledCut p).2 ≤ Stage.body.length + 1) ∧
      (∀ p, (scheduledCut p).1 ≤ (scheduledCut p).2) ∧
        ∀ p q, p.next? = some q → (scheduledCut p).2 ≤ (scheduledCut q).1 := by
  refine ⟨fun p => ?_, fun p => ?_, fun p q next => ?_⟩
  · cases p <;> decide
  · cases p <;> decide
  · cases p <;> cases q <;> simp [HostPosition.next?] at next <;> decide

/-- **A decoder that starts at the host's start transcript.** It decodes no stages to
`H.start`, and any other list of stages with `dec`. The first step starts at stage `0`, so this
is the start law of a reading (`scheduledCut_laws`). -/
def startingDecode (H : Host)
    (dec : (s : Shape) → PublicStatement s → List StageMoves → H.Transcript s) :
    (s : Shape) → PublicStatement s → List StageMoves → H.Transcript s
  | s, i, [] => H.start s i
  | s, i, l@(_ :: _) => dec s i l

/-- **The reading of the scheduled host at `scheduledCut` obeys its laws** when its decoder
maps no stages to the start transcript. `startingDecode` gives such a decoder. -/
theorem scheduledCut_laws
    (decode : (s : Shape) → PublicStatement s → List StageMoves → H.Transcript s)
    (expose : (s : Shape) → (p : HostPosition) → List StageMoves → H.Draws s p)
    (start : ∀ s i, decode s i [] = H.start s i) :
    (scheduledReading H σ facts batches ext hostFree extFree scheduledCut decode
      expose).Laws :=
  scheduledReading_laws H σ facts batches ext hostFree extFree scheduledCut decode expose
    scheduledCut_ordered.1 scheduledCut_ordered.2.1 scheduledCut_ordered.2.2 fun s i l hl => by
      simp only [scheduledCut, List.take_zero, List.map_eq_nil_iff] at hl
      subst hl
      exact start s i

end BinaryJoltQed.Piop.Composition.Full
