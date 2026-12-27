import BinaryJoltQed.Piop.Memory.Read.Defs.Epoch1.Protocol
import BinaryJoltQed.Spec.Defs.PortId
import BinaryJoltQed.Piop.Reduce.Ports.Defs.Family

/-!
# The memory read port plan over named port families

The RAM port plan of the verifier lists the occupied port families in a fixed key order. Each
family tells the memory read batch two bits: whether some active port reads an old word through
the virtual read, and whether the family writes RAM. This file names the families by `PortId`
instead of by the two straddle families. Any extension supplies its two bits through a single
function on `PortId`.

## Main definitions

* `occupiedIds`: the occupied families in the order of the RAM port plan.
* `zicclsmIds`, `zicclsmOccupied`: the straddle families of a port geometry, as `PortId`s.
* `portReadPlan`: the memory read plan of a list of families.
* `zicclsmReads`: the two bits of each straddle family.
* `portReadProtocol`: the epoch-1 memory read batch at that plan.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Memory.Read.General

open Interactive Interaction
open BinaryJoltQed.Verifier.Transcript (F128)
open BinaryJoltQed.Piop.Ports (PortId)
open BinaryJoltQed.Piop.Reduce.Ports (PortGeometry occupiedFamilies)
open BinaryJoltQed.Piop.Memory.Read.Epoch1 (ReadFamily ReadPlan crossingFamily)

/-- **The occupied port families in the order of the RAM port plan.** The plan keeps every
family whose occupancy bit is set, in the order of `PortId.all`: the two Keccak partitions,
then the ten Xbigint classes, then the two straddle families.

Read `occupied id` as "the statement has records of family `id`". The list is a sublist of
`PortId.all`, so it has no repeated family.

`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamPortPlan::with_straddle`,
`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamPortPlan::families` -/
def occupiedIds (occupied : PortId → Bool) : List PortId :=
  PortId.all.filter occupied

/-- **The occupancy of a family under Zicclsm alone.** A straddle family is occupied when the
port geometry says so. No Keccak or Xbigint family is occupied.

`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamPortPlan::with_straddle` -/
def zicclsmOccupied (geometry : PortGeometry) (id : PortId) : Bool :=
  match id.straddle? with
  | some family => geometry.occupied family
  | none => false

/-- **The occupied straddle families as port family names**, in key order: the load family
before the store family. This is today's family list `occupiedFamilies` renamed into `PortId`.

`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamPortPlan::with_straddle` -/
def zicclsmIds (geometry : PortGeometry) : List PortId :=
  (occupiedFamilies geometry).map PortId.ofStraddle

/-- **The memory read plan of a list of port families.** Each family contributes one entry, in
list order. The entry holds the family's two bits: it reads virtually, and it writes.

Read `reads id` as the contract that family `id` gives the memory read batch. Keccak and
Xbigint supply their own `reads` function. Rust sets the first bit when some active port of the
family has an old word, and the second when the family lowers to a writer.

`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamPortFamily`,
`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamPortFamily::reads_virtually` -/
def portReadPlan (reads : PortId → ReadFamily) (ids : List PortId) : ReadPlan :=
  ids.map reads

/-- **The two bits of each straddle family.** Both straddle families read their two words
virtually, and only the store family writes. A family outside Zicclsm gets an entry with
neither bit. The lists `zicclsmIds` never contain such a family.

`crates/binary-jolt-verifier/src/stages/reduce/ports/direction/straddle.rs::FamilyLowering::straddle`,
`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamPortPlan::with_straddle` -/
def zicclsmReads (id : PortId) : ReadFamily :=
  match id.straddle? with
  | some family => crossingFamily (family == .store)
  | none => ⟨false, false⟩

/-- **The epoch-1 memory read batch at the plan of a list of port families.** It is
`Epoch1.readProtocol` at `portReadPlan reads ids`, with the port data `hooks` of that plan.

The batch itself does not look at family names. It reads only the two bits of each entry, so
the same script serves any set of extensions.

`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamReadPorts::read_memory` -/
def portReadProtocol (config : ReadConfig) (oracle : OracleBundle)
    (bitsOf : oracle.Data → ReadBits config) (reads : PortId → ReadFamily) (ids : List PortId)
    (hooks : PortHooks config oracle (portReadPlan reads ids).toPortPlan) :
    Choreo.OracleScript (ReadInput config × Option F128) oracle
      (ConfiguredOutput config (portReadPlan reads ids).toPortPlan) oracle
      (configuredProtocolSpec (portReadPlan reads ids).toPortPlan config.logKRam config.logT)
      Unit Unit :=
  Epoch1.readProtocol config oracle bitsOf (portReadPlan reads ids) hooks

end BinaryJoltQed.Piop.Memory.Read.General
