import BinaryJoltQed.Piop.Binary.Defs.CommittedPointer
import BinaryJoltQed.Piop.Binary.Defs.Records
import BinaryJoltQed.Spec.Full.Proofs.Registration

/-!
# The record reduction of a stored pointer

The verifier runs the record reduction of a binary family on the pointer stored in the family's
auxiliary columns. Two of its parameters then come from the pointer. The pointer it reads is the
stored one, and its record point has $\lceil \log_2 B \rceil$ coordinates, for the capacity
$B$. This file fixes both by definition, so later statements about the stored pointer need no
premise that ties them.

## Main definitions

* `CommittedPointer.recordReduction`: the record reduction that reads a stored pointer.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary.CommittedPointer

open Interactive Verifier.Transcript
open VirtualOperands (SourceId Weight)

variable {O : OracleBundle} {logT : ℕ} (pointer : CommittedPointer O logT)

/-- **The record reduction that reads a stored pointer.** Its pointer is the stored pointer.
Its record point has $\lceil \log_2 B \rceil$ coordinates, for the family's capacity $B$.

How to read it: `word`, `sources`, `weight` and `writes` are the other fields of
`RecordReduction`, unchanged. The live count must be at most the capacity.

Why the premise: Rust's `RecordReduction::new` rejects more live records than the capacity.
`RecordPieces::new` rejects a record point whose length is not $\lceil \log_2 B \rceil$. So the
round count is the one Rust accepts.
`crates/binary-jolt-verifier/src/stages/link/binary/gf.rs::RecordReduction::new`,
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/pieces.rs::RecordPieces::new` -/
def recordReduction {live : ℕ} (hLive : live ≤ pointer.family.capacity)
    (word : O.Data → Weight F128) (sources : List SourceId) (weight : SourceId → Weight F128)
    (writes : Bool) : RecordReduction O where
  logT := logT
  logRecords := Full.clog2 pointer.family.capacity
  live := live
  live_le := hLive.trans (Full.le_two_pow_clog2 _)
  pointer := pointer.toDigitPointer
  word := word
  sources := sources
  weight := weight
  writes := writes

end BinaryJoltQed.Piop.Binary.CommittedPointer
