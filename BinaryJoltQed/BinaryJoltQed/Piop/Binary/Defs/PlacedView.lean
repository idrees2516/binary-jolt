import BinaryJoltQed.Piop.Binary.Defs.Canonical
import BinaryJoltQed.Piop.Binary.Defs.WordClaim

/-!
# The binary record reduction fixed by the placement

`BinaryView.canonicalRecords` fixes the sources, their weights and the write flag from the
view's kind. It still takes three facts from the view: the kind, the record dimension and the
committed word. A view may set them apart from the committed pointer. This file fixes all three
from the pointer's placed family.

* The kind is the family's: Xgf128 when the family's GF flag is set, else Zbc.
* The record dimension is $\lceil \log_2 B \rceil$ for the family capacity $B$. Rust's hosted
  product has this many rounds, and `RecordPieces::new` accepts only this length.
* The committed word is the placed word: the committed bits of the word group, zero past the
  capacity.

The class tiles, the live count, the trace sources and the pointers stay the view's. They are
public tables or trace tables, and the placement does not fix them.

## Main definitions

* `BinaryKind.ofGf`: the kind of a binary family from its GF flag.
* `BinaryView.onPlacement`: a view with its kind, record dimension and word set by the pointer.
* `RecordReduction.ofPlacement`: the record reduction of that view, the one the verifier runs.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier.Transcript

variable {O : OracleBundle}

/-- **The kind of a binary family**, from its GF flag: Xgf128 when it is set, else Zbc.
`crates/binary-jolt-verifier/src/stages/link/binary/descriptor.rs::BinaryRecordShape::is_gf` -/
def BinaryKind.ofGf : Bool → BinaryKind
  | true => .gf128
  | false => .carryless

namespace BinaryView

/-- **The view of a binary family on its placement.** It is `base` with three fields
set by the committed pointer.

* The kind is the family's kind.
* The record dimension is $\lceil \log_2 B \rceil$ for the family capacity $B$.
* The committed word of each record is the placed word of the word group.

How to read it: every other field is `base`'s. These are the class tiles, the live count, the
trace sources and the pointers.

Why the premise: `hLive` says the live records fit in the record cube of the capacity. The
view must fit its live records in its cube, so the new dimension needs this fact. Rust's class
tiles take their live records from the family's reservation.
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::rounds`,
`binary/descriptor.rs::BinaryRecordShape::word_layouts`,
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::register` -/
def onPlacement (base : BinaryView O) (pointer : CommittedPointer O base.logT)
    (hLive : base.live ≤ 2 ^ Full.clog2 pointer.family.capacity) : BinaryView O :=
  { base with
    kind := BinaryKind.ofGf pointer.family.gf
    logRecords := Full.clog2 pointer.family.capacity
    live_le := hLive
    committed := pointer.placedWord }

end BinaryView

/-- **The record reduction that the verifier runs on a placed binary family**, for the gather
draw $(\rho, \sigma, \lambda)$.

It is the canonical reduction of the view on the placement. So every field is fixed.
* The record dimension is $\lceil \log_2 B \rceil$ for the capacity $B$.
* The digits are the committed pointer's stored digits.
* The word is the placed word of the word group.
* The sources are the family kind's, in wire order, with their gather weights.
* The write term is on exactly for an Xgf128 family.

How to read the arguments: `base` gives the class tiles, the live count and the trace sources.
`pointer` is the committed pointer of the family. `hLive` is the premise of
`BinaryView.onPlacement`.
`crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare` -/
def RecordReduction.ofPlacement (base : BinaryView O) (pointer : CommittedPointer O base.logT)
    (hLive : base.live ≤ 2 ^ Full.clog2 pointer.family.capacity)
    (rho sigma : Fin (Full.clog2 pointer.family.capacity) → F128) (lambdas : Fin 5 → F128) :
    RecordReduction O :=
  (base.onPlacement pointer hLive).canonicalRecords pointer.toDigitPointer rho sigma lambdas

end BinaryJoltQed.Piop.Binary
