import BinaryJoltQed.InstructionSet.Full.Union
import BinaryJoltQed.Piop.Binary.Defs.Roles
import BinaryJoltQed.Spec.Defs.PortId
import BinaryJoltQed.Spec.Full.Epoch1.Census

/-!
# The record typing of every configuration

The full relation counts the records of a run by a `RecordTyping`. It gives the record type that
each retired instruction needs. This module gives that typing for every member set and for the
instruction set of every configuration.

Each add-on step needs exactly one record, whose type is its class, except a Zbc step with
destination `x0`, which needs none:

* a Zbc step with a nonzero destination has the carryless multiply class of its operation;
* an Xgf128 step has the field multiply class of its operation;
* an Xkeccak step has the short or the sponge partition of its call;
* an Xbigint step has the class of its flavour.

The class orders are the ones the record checks already use: `Piop.Binary.carrylessOp`,
`Piop.Binary.gfOp`, `Piop.Ports.keccakSponge` and `Piop.Ports.bigintFlavour`.

## Main definitions

* `carrylessClass`, `gfClass`: the class index of a Zbc or an Xgf128 operation.
* `zbcTyping`, `gf128Typing`, `keccakTyping`, `bigintTyping`: the typings of the add-on sets.
* `RecordTyping.union`: the typing of a union of sets, from a typing of each set.
* `memberTyping`: the typing of each member set.
* `fullTyping`: the typing of the instruction set of a configuration.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open BinaryJoltQed.Bytecode (Configuration)
open BinaryJoltQed.Full (InstructionSet fullSet Member PresentMember zbcSet gf128Set keccakSet
  bigintSet)
open BinaryJoltQed.Spec.Full.Epoch1 (RecordTyping rv64imTyping)

/-- The class index of a Zbc operation: 0 for `CLMUL`, 1 for `CLMULH`, 2 for `CLMULR`.
It inverts `Piop.Binary.carrylessOp`.
`crates/binary-jolt-arith/src/bytecode/mode.rs::Mode::for_instruction` -/
def carrylessClass : BinaryJoltQed.Full.Zbc.Op → Fin 3
  | .clmul => 0
  | .clmulh => 1
  | .clmulr => 2

/-- The class index of an Xgf128 operation: 0 for multiply, 1 for multiply-accumulate, 2 for
Horner. It inverts `Piop.Binary.gfOp`.
`crates/binary-jolt-arith/src/bytecode/mode.rs::Mode::for_instruction` -/
def gfClass : Ext.Gf128.Op → Fin 3
  | .mul => 0
  | .macc => 1
  | .horner => 2

/-- **The record typing of Zbc.** A Zbc step with a nonzero destination needs one carryless
multiply record of its operation's class. A step with destination `x0` needs none: the bytecode
lowers it to a `NOOP` row with no mode, so no cycle counts it, and the tracer pushes no record.
`crates/binary-jolt-arith/src/bytecode/lower.rs::Bytecode::family_row`,
`crates/binary-jolt-tracer/src/source_trace/segment/replay/exec.rs::execute_binary_mini`,
`crates/binary-jolt-prover/src/plane/precompile.rs::PrecompileCycles::record` -/
def zbcTyping : RecordTyping zbcSet where
  recordType instruction _ :=
    if instruction.rd = 0 then none
    else some (.carrylessMultiply (carrylessClass instruction.op))

/-- **The record typing of Xgf128.** Every Xgf128 step needs one field multiply record of its
operation's class. Its destination is a register pair, never `x0`: the bytecode and the tracer
reject every other register.
`crates/binary-jolt-arith/src/bytecode/lower.rs::Bytecode::family_row`,
`crates/binary-jolt-tracer/src/source_trace/segment/replay/exec.rs::execute_binary_mini`,
`crates/binary-jolt-prover/src/plane/precompile.rs::PrecompileCycles::record` -/
def gf128Typing : RecordTyping gf128Set where
  recordType instruction _ := some (.gfMultiply (gfClass instruction.op))

/-- **The record typing of Xkeccak.** Every Keccak call needs one record of its partition.
`KECCAKF` and `KECCAKF_XOR` use the sponge partition. The two 64-byte digests use the short one.
`crates/binary-jolt-arith/src/keccak.rs::KeccakPartition::of` -/
def keccakTyping : RecordTyping keccakSet where
  recordType call _ := some (.keccak (Ports.keccakSponge call))

/-- **The record typing of Xbigint.** Every Xbigint call needs one record of its flavour.
The flavour index is twice the modulus slot, plus one for `INVMOD`.
`crates/binary-jolt-prover/src/family/counts.rs::FamilyCallCounts::declarations` -/
def bigintTyping : RecordTyping bigintSet where
  recordType call _ := some (.bigint (Ports.bigintFlavour call))

/-- **The typing of a union of instruction sets.** An instruction of the union is a pair of a
set and an instruction of that set. Its record type is the one that set's typing gives.
`crates/binary-jolt-prover/src/family/counts.rs::FamilyCallCounts::declarations` -/
def RecordTyping.union {Id : Type} {sets : Id → InstructionSet}
    (typings : (id : Id) → RecordTyping (sets id)) :
    RecordTyping (InstructionSet.union sets) where
  recordType instruction state := (typings instruction.1).recordType instruction.2 state

/-- **The typing of each member set.** The base set uses `rv64imTyping`. Each add-on set uses
its own typing above.
`crates/binary-jolt-prover/src/family/counts.rs::FamilyCallCounts::declarations` -/
def memberTyping : (member : Member) → RecordTyping member.set
  | .base => rv64imTyping
  | .zbc => zbcTyping
  | .gf128 => gf128Typing
  | .keccak => keccakTyping
  | .bigint => bigintTyping

/-- **The record typing of a configuration.** An instruction of `fullSet configuration` has the
record type that its member's typing gives. The relation for users fixes this typing.
`crates/binary-jolt-prover/src/family/counts.rs::FamilyCallCounts::declarations` -/
def fullTyping (configuration : Configuration) : RecordTyping (fullSet configuration) :=
  RecordTyping.union fun member : PresentMember configuration => memberTyping member.1

end BinaryJoltQed.Piop.Composition.Full
