import BinaryJoltQed.Piop.Composition.Full.Defs.PublicStatement

/-!
# The full host's transcript

The verifier's transcript is one flat stream. It holds field elements and natural-number words,
such as the primes and counts of the integer front. This file gives the full host its transcript
type: the public statement, then the atoms the verifier has absorbed so far.

The start transcript is the statement with no atoms. The reading of the scheduled host
(`scheduledReading`, `startingDecode`) asks only that the decoder map no stages to the start
transcript. Any function of the statement fits that law, so this start value fits it.

All three definitions live in `Type`, as `HostObjects` asks.

## Main definitions

* `TranscriptAtom`: one absorbed value, a field element or a word.
* `HostTranscript`: the statement and the atoms absorbed so far.
* `hostStart`: the transcript after the commitments, with no atoms.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine

open Spec.Full.Epoch1 (Shape)
open Verifier.Transcript (F128)

/-- **One value that the verifier absorbs into its transcript.** It is a field element of
`F128` or a natural-number word.

Why words: the integer front absorbs primes and counts as integers. A word keeps them exact.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
inductive TranscriptAtom : Type
  /-- A field element. -/
  | field (x : F128)
  /-- A natural-number word. -/
  | word (n : ℕ)

/-- **The full host's transcript at shape `s`.** It is the public statement, then the atoms
absorbed so far, oldest first.

How to read it: the first component never changes during a run. Each exchange appends to the
second component.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
abbrev HostTranscript (s : Shape) : Type :=
  PublicStatement s × List TranscriptAtom

/-- **The transcript after the commitments**: the statement `i` and no atoms yet.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
def hostStart (s : Shape) (i : PublicStatement s) : HostTranscript s :=
  (i, [])

/-- The start transcript holds the statement it starts from. -/
@[simp]
theorem hostStart_fst (s : Shape) (i : PublicStatement s) : (hostStart s i).1 = i :=
  rfl

/-- The start transcript has absorbed nothing. -/
@[simp]
theorem hostStart_snd (s : Shape) (i : PublicStatement s) : (hostStart s i).2 = [] :=
  rfl

end BinaryJoltQed.Piop.Composition.Full.Spine
