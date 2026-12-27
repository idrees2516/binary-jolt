import BinaryJoltQed.Piop.Composition.Full.KeccakLink.BlockLifts

/-!
# The Keccak early link of one committed corner

`KeccakLinkInputs` takes the flag cells, the aux reads and the block lifts as inputs. This file
builds one value of it from a Keccak corner of the committed shape, the table view and the
link's values. The flag cells are the corner's by definition. So the flag column identity keeps
only the premise that the view reads the flag cells.

## What Rust does

`finish_link` assembles the link from the shape's outputs, the aux reads at the cycle point and
the blocks of the cycle segment
(`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::KeccakPortShape::finish_link`).

## What stays an input

`KeccakLinkValues` holds what the prover sends and the record point the router draws. The cycle
point $r_3$ and the partition's link draw `KeccakEarlyDraws` are draws as well. None of them is
a function of the committed data.

## Main definitions

* `cornerLinkInputs`: the link's inputs for corner `c`.

## Main statements

* `cornerLinkInputs_flagCell`, `cornerLinkInputs_reads`, `cornerLinkInputs_blocks`: the flag
  cells, the aux reads and the block lifts, by definition.
* `cornerLinkInputs_flagColumn_eq_keccakFlagBit`: the early partition's flag column is the flag
  bit of the committed corner table, given that the view reads the flag cells.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier Verifier.Transcript
open Spec.Full.Epoch1 (Shape)
open Composition.Full (committedCorners committedKeccakRecords committedBundle)
open BinaryJoltQed.Piop.Keccak.Link (cornerCapacity LocalLogsOf)
open Ledger.Full (KeccakShape)

variable {logT : ℕ}

/-- **The Keccak early link's inputs for corner `c`.**

How to read it. The record bits are those of the corner's capacity. The flag cells and the
block lifts read the corner's committed cells. The aux reads are those `link_reads` computes.

Why each argument is there. `point` is the cycle point $r_3$. `draws` is the partition's draw in
the link's parameter block; the aux reads take its padding and mirror coefficients. `values` holds
the sent values and the record point.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::KeccakPortShape::finish_link` -/
def cornerLinkInputs (s : Shape) (keccak : KeccakShape) (c : Fin keccak.partitions.length)
    (view : Cycles.SizedTable logT (committedBundle s)) (point : Fin logT → F128)
    (draws : KeccakEarlyDraws (keccakCycleShape logT))
    (values : KeccakLinkValues (keccakRecordBits (cornerCapacity keccak s.records c))) :
    KeccakLinkInputs view (keccakCycleShape logT) where
  recordBits := keccakRecordBits (cornerCapacity keccak s.records c)
  flagCell := cornerFlagCell s keccak c logT view.logCommittedSheets
  reads := keccakCycleReads point draws
  blocks := cornerCycleBlocks s keccak c _ logT view.logCommittedSheets
  values := values

variable (s : Shape) (keccak : KeccakShape) (c : Fin keccak.partitions.length)
  (view : Cycles.SizedTable logT (committedBundle s)) (point : Fin logT → F128)
  (draws : KeccakEarlyDraws (keccakCycleShape logT))
  (values : KeccakLinkValues (keccakRecordBits (cornerCapacity keccak s.records c)))

/-- **The flag cells are corner `c`'s.** -/
theorem cornerLinkInputs_flagCell :
    (cornerLinkInputs s keccak c view point draws values).flagCell =
      cornerFlagCell s keccak c logT view.logCommittedSheets :=
  rfl

/-- **The aux reads are those `link_reads` computes.** -/
theorem cornerLinkInputs_reads :
    (cornerLinkInputs s keccak c view point draws values).reads =
      keccakCycleReads point draws :=
  rfl

/-- **The blocks are corner `c`'s cycle blocks.** -/
theorem cornerLinkInputs_blocks :
    (cornerLinkInputs s keccak c view point draws values).blocks =
      cornerCycleBlocks s keccak c _ logT view.logCommittedSheets :=
  rfl

/-- **The early partition's flag column is the flag bit of the committed corner table.**

How to read it. At the record vertex `x`, the record column of flag `f` equals flag `f` of the
record of rank `vertexIndex x` in corner `c`'s committed table.

Why each premise is there. `readsFlags`: the view reads the corner's flag cells from the sheets.
`admittedShape` and `hlogs` build the committed corners, as the port exit does. The placement
premise of `KeccakLinkInputs.flagColumn_eq_keccakFlagBit` holds by definition.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/claims.rs:39` (in `link_claims`) -/
theorem cornerLinkInputs_flagColumn_eq_keccakFlagBit (admittedShape : s.IndexCompatible)
    (hlogs : LocalLogsOf keccak s.records) (data : (committedBundle s).Data)
    (readsFlags : ViewReadsFlagCells keccak c view data)
    (f : Fin 2) (x : Vertex (keccakRecordBits (cornerCapacity keccak s.records c))) :
    (keccakEarlyPartition (keccakCycleShape logT) draws
        (cornerLinkInputs s keccak c view point draws values).link).column data
        ((keccakCycleShape logT).flagPosition f) x =
      keccakFlagBit (cornerPortTable (committedCorners admittedShape hlogs
        (committedKeccakRecords (keccak := keccak)) data) c) f (vertexIndex x) :=
  (cornerLinkInputs s keccak c view point draws values).flagColumn_eq_keccakFlagBit
    admittedShape hlogs c rfl draws data readsFlags f x

end BinaryJoltQed.Piop.Reduce.Ports.Ported
