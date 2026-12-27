import BinaryJoltQed.Records.PublicTiles.Class
import BinaryJoltQed.Spec.Full.Defs.Header

/-!
# The class tiles of a binary family

The verifier tiles the records of a binary family by class. It reads one live count per class
from the public statement and passes the counts, in catalogue order, to the dyadic tiler. The
tiles cover the shared ranks from zero up to the family's live count.

This file gives those inputs as a `Census`, the library's model of the dyadic tiler
(`Records.PublicTiles`). So the tiles, the ranks and the live count are the census's. A class
that the statement omits has count zero and no tile.

## Main definitions

* `Full.Epoch1.binaryKind`: the family kind of a binary family from its GF flag.
* `Full.Epoch1.binaryClass`: the record type of each of its three classes.
* `Full.Epoch1.binaryCensus`: its class counts, read from the statement's record entries.
-/

namespace BinaryJoltQed.Full.Epoch1

open Records.PublicTiles (Census)

/-- **The family kind of a binary family**, from its GF flag: Xgf128 when it is set, else Zbc.
`binaryFamilies` and `BinaryFamily.kind` read the flag the same way.
`crates/binary-jolt-verifier/src/stages/hosted/gf.rs::rounds` -/
def binaryKind (gf : Bool) : FamilyKind :=
  if gf then .gfMultiply else .carrylessMultiply

/-- **The record type of class `op` of a binary family**: `GfMultiply(op)` or
`CarrylessMultiply(op)`. The class index is the one the product roles use.
`crates/binary-jolt-verifier/src/bitz/bridge/gf.rs::roles` -/
def binaryClass (gf : Bool) : Fin 3 → RecordType :=
  if gf then RecordType.gfMultiply else RecordType.carrylessMultiply

/-- **The class census of a binary family**: the live count of each of its three classes, in
catalogue order, read from the statement's record entries.

How to read it: `Census.tiles` turns these counts into the dyadic class tiles, and
`Census.live` is their sum. An absent class counts zero. So it adds no tile, as Rust omits it.
`crates/binary-jolt-arith/src/family/capacity/entries.rs::RecordEntries::class_tiles`,
`crates/binary-jolt-arith/src/family/dyadic_tiles.rs::DyadicTiledTable::from_counts` -/
def binaryCensus (entries : RecordEntries) (gf : Bool) : Census (Fin 3) where
  order := List.finRange 3
  distinct := List.nodup_finRange 3
  complete := List.mem_finRange
  count op := entries.liveCount (binaryClass gf op)

end BinaryJoltQed.Full.Epoch1
