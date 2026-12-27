import BinaryJoltQed.Piop.Integer.Exponent.Defs.Interface
import BinaryJoltQed.Piop.Keccak.ArkLib.Reduction

/-!
# The oracles of the joint BitZ and Keccak chain

The chain runs the BitZ layers and the Keccak GKR layers as one stream of ticks. Both streams
must read one oracle bundle. That bundle is the sum of the integer protocol's oracles and the
committed Keccak tables. Each stream reads its own side through a projection.

## Main definitions

* `jointOracles`: the integer protocol's oracles beside the Keccak tables.
* `exponentRoute`, `keccakRoute`: the projections to each side.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Integer

open Interactive Interaction
open BinaryJoltQed.Verifier.Transcript (F128)
open BinaryJoltQed.Piop.Keccak (Shape keccakTables)

variable (s : SplitSources) (a : ExponentSchedule s.system.logBits) (shape : Shape)

/-- **The oracles of the joint chain**: the integer protocol's oracles for the sources `s` and
the schedule `a`, beside the Keccak tables of shape `shape`. A datum is a pair of one datum of
each side. A query names its side and is answered there.

The BitZ stream and the Keccak stream run as one chain, which needs one bundle. Each stream
reads only its own side.
`crates/binary-jolt-verifier/src/chains.rs:23` (`Chains`) -/
abbrev jointOracles : OracleBundle :=
  (exponentOracles s a).sum (keccakTables shape F128)

/-- **The BitZ side of the joint oracles**: `OracleMap.fst`. It keeps the first datum and sends
each query to the integer protocol's oracles. -/
abbrev exponentRoute : OracleMap (jointOracles s a shape) (exponentOracles s a) :=
  OracleMap.fst _ _

/-- **The Keccak side of the joint oracles**: `OracleMap.snd`. It keeps the second datum and
sends each query to the Keccak tables. -/
abbrev keccakRoute : OracleMap (jointOracles s a shape) (keccakTables shape F128) :=
  OracleMap.snd _ _

end BinaryJoltQed.Piop.Integer
