import BinaryJoltQed.Piop.Composition.Full.Interface.Proof

/-!
# The honest view as a projection of the verifier's honest run

The host's honest view `HonestView` is a field. Nothing in `Host` ties it to the verifier after
the commitments, `remaining`. A host could name views that no run of `remaining` produces.

This file states the tie. Read the transcript of one honest run of `remaining` at the six host
positions. Each reading must be an honest view. So the views that the add-ons' obligations
quantify over include every view of a real run.

## How a transcript is read

A reading cuts the transcript into the moves of the verifier's stages, in order (`log`). The
host's step at a position covers a range of stages (`cut`). The host's transcript before the
step is decoded from the stages before the range, and the one after from the stages through it.
The laws (`HostReading.Laws`) say that the log loses nothing, that the first step starts at the
host's start transcript, and that each step starts after the one before it ends. So the reading
at the next position extends the previous one by the stages between
(`HostReading.Laws.take_next`).

For the host whose verifier is the schedule (`Host.scheduled`), `TranscriptSplit.lean` builds
the log by splitting the full wire at each stage and proves the laws.

## Main definitions

* `StageMoves`: the moves of one stage, its protocol spec with a transcript of it.
* `HostPosition.next?`: the host's next position in the verifier's order.
* `HostReading`: a reading of the host's steps at each position from a transcript of the wire.
* `HostReading.Laws`: the laws of a reading.
* `HonestViewProjects`: every reading of an honest run of `remaining` is an honest view.

## Main results

* `HostReading.Laws.read_start`: the first step starts at the host's start transcript.
* `HostReading.Laws.take_next`: the transcript before the next step extends the one after a step.
* `HonestViewProjects.hostStep`: such a reading of an honest run gives a host step at each
  position.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction Choreo OracleComp
open Spec.Full.Epoch1 (Shape)

/-- **The moves of one stage**: its protocol spec with a transcript of a run of it. -/
abbrev StageMoves : Type 1 := Σ p : OracleProtocolSpec, OracleTranscript p

/-- **The host's next position** in the verifier's order, if any. -/
def HostPosition.next? : HostPosition → Option HostPosition
  | .beforeOuter => some .outer
  | .outer => some .beforeSlots
  | .beforeSlots => some .afterCycles
  | .afterCycles => some .bytecode
  | .bytecode => some .reduce
  | .reduce => none

/-- **A reading of the host's steps from a transcript of the verifier.**

* `log s tr` cuts the transcript `tr` of the wire into the moves of each stage, in order.
* The host's step at `p` covers the stages from `(cut p).1` up to, but not including,
  `(cut p).2`.
* `decode s i l` is the host's transcript after the stages `l`, at the statement `i`.
* `expose s p l` is what the host exposes at `p`, read from the stages `l` through its step.

A reading has no laws of its own. `HostReading.Laws` states them. -/
structure HostReading (H : Host) where
  /-- The moves of each stage of a transcript of the wire, in order. -/
  log : (s : Shape) → OracleTranscript (H.wire s) → List StageMoves
  /-- The stages before the host's step at a position, and through it. -/
  cut : HostPosition → ℕ × ℕ
  /-- The host's transcript after a list of stages, at a statement. -/
  decode : (s : Shape) → PublicStatement s → List StageMoves → H.Transcript s
  /-- The values the host exposes at a position, read from the stages through its step. -/
  expose : (s : Shape) → (p : HostPosition) → List StageMoves → H.Draws s p

namespace HostReading

variable {H : Host} (R : HostReading H)

/-- **The reading at a position.** At the statement `i` and the transcript `tr`, it gives the
host's transcript before the step at `p`, the values exposed and the transcript after. -/
def read (s : Shape) (i : PublicStatement s) (tr : OracleTranscript (H.wire s))
    (p : HostPosition) : H.Transcript s × H.Draws s p × H.Transcript s :=
  (R.decode s i ((R.log s tr).take (R.cut p).1), R.expose s p ((R.log s tr).take (R.cut p).2),
    R.decode s i ((R.log s tr).take (R.cut p).2))

/-- **The laws of a reading.**

* `log_injective`: the log loses nothing. Two transcripts with the same stage moves are equal.
* `cut_le_length`: every step ends inside the log.
* `start`: the stages before the first step decode to the host's start transcript.
* `cut_mono`: each step ends no earlier than it starts.
* `chain`: the next step starts no earlier than the step before it ends. The stages in between
  belong to the add-ons' exchanges or to host stages that expose nothing. -/
structure Laws : Prop where
  /-- The log of a transcript determines it. -/
  log_injective : ∀ s, Function.Injective (R.log s)
  /-- Every step ends inside the log. -/
  cut_le_length : ∀ s tr p, (R.cut p).2 ≤ (R.log s tr).length
  /-- The first step starts at the host's start transcript. -/
  start : ∀ s i tr, R.decode s i ((R.log s tr).take (R.cut .beforeOuter).1) = H.start s i
  /-- Each step ends no earlier than it starts. -/
  cut_mono : ∀ p, (R.cut p).1 ≤ (R.cut p).2
  /-- The next step starts no earlier than the step before it ends. -/
  chain : ∀ p q, p.next? = some q → (R.cut p).2 ≤ (R.cut q).1

variable {R}

/-- **The first step starts at the host's start transcript.** -/
theorem Laws.read_start (h : R.Laws) (s : Shape) (i : PublicStatement s)
    (tr : OracleTranscript (H.wire s)) : (R.read s i tr .beforeOuter).1 = H.start s i :=
  h.start s i tr

/-- **The next step's stages extend the previous step's.** The stages before the step at `q`
are the stages through the step at `p`, followed by the stages between the two steps. -/
theorem Laws.take_next (h : R.Laws) {p q : HostPosition} (hq : p.next? = some q) (s : Shape)
    (tr : OracleTranscript (H.wire s)) :
    (R.log s tr).take (R.cut q).1 = (R.log s tr).take (R.cut p).2 ++
      ((R.log s tr).drop (R.cut p).2).take ((R.cut q).1 - (R.cut p).2) := by
  rw [← List.take_add, Nat.add_sub_of_le (h.chain p q hq)]

end HostReading

/-- **The honest view contains every view of an honest run of the verifier.** The reading `R`
obeys its laws. Take an honest input `x` with witness `w`. Run the honest prover on its route with
the verifier `remaining`, on the honest commitment. For every possible outcome and every position
`p`, the reading at `p` of the outcome's transcript is an honest view.

`honestView_exists` says that a view continues from every transcript. This says that the views
of the real run are among them. Together they tie `HonestView` to `remaining`.

For `Host.scheduled`, `TranscriptSplit.lean` supplies a lawful reading. The views remain: the
host's `HonestView` must be defined as, or shown to contain, the readings of the stages.
`Host.scheduled` keeps the view of the host it is given.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
structure HonestViewProjects (H : Host) (R : HostReading H) : Prop where
  /-- The reading obeys its laws. -/
  laws : R.Laws
  /-- Every reading of an honest run is an honest view. -/
  honest : ∀ s (x : H.Input s) (w : H.Witness s), H.HonestInput s x w →
    ∀ obs ∈ support (Choreo.jointRun (fun (_ : Unit) => H.remaining s (H.honestRoute s x w) x.1)
      () (H.commit s x w) ()),
    ∀ p, H.HonestView s x w p (R.read s x.1 obs.1 p).1 (R.read s x.1 obs.1 p).2.1
      (R.read s x.1 obs.1 p).2.2

/-- **A reading of an honest run gives a host step at each position.** -/
def HonestViewProjects.hostStep {H : Host} {R : HostReading H}
    (h : HonestViewProjects H R) {s : Shape} {x : H.Input s} {w : H.Witness s}
    (hw : H.HonestInput s x w) {obs}
    (hobs : obs ∈ support (Choreo.jointRun
      (fun (_ : Unit) => H.remaining s (H.honestRoute s x w) x.1) () (H.commit s x w) ()))
    (p : HostPosition) : HostStep H s x w p :=
  ⟨(R.read s x.1 obs.1 p).1, (R.read s x.1 obs.1 p).2.1, (R.read s x.1 obs.1 p).2.2,
    h.honest s x w hw obs hobs p⟩

/-- **The host's first step in a reading of an honest run starts at the start transcript.** -/
theorem HonestViewProjects.hostStep_start {H : Host} {R : HostReading H}
    (h : HonestViewProjects H R) {s : Shape} {x : H.Input s} {w : H.Witness s}
    (hw : H.HonestInput s x w) {obs}
    (hobs : obs ∈ support (Choreo.jointRun
      (fun (_ : Unit) => H.remaining s (H.honestRoute s x w) x.1) () (H.commit s x w) ())) :
    (h.hostStep hw hobs .beforeOuter).before = H.start s x.1 :=
  h.laws.read_start s x.1 obs.1

end BinaryJoltQed.Piop.Composition.Full
