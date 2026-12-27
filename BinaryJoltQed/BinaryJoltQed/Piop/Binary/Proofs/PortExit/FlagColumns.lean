import BinaryJoltQed.Piop.Binary.Proofs.PortExit.GroupFlags
import BinaryJoltQed.Piop.Binary.Proofs.MirrorDigit
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Columns
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Increment
import BinaryJoltQed.Piop.Composition.Full.KeccakLink.CommittedFlags

/-!
# The flag columns of the Keccak link match the corner table, and the member's cube sum

`FlagColumnsMatch` asks two things of an early partition. Its record bits are the corner's.
At each record its flag column is the flag bit of the corner's committed table. This file
derives the second clause from `KeccakLinkInputs.flagColumn_eq_keccakFlagBit`. The first
clause is a fact about the link's shape, so it stays a premise.

It then proves that the `GroupFlags` member's cube sum is `keccakGroupFlagsSum` of the corner
table. The sum over the Boolean cube becomes a sum over record ranks. At each vertex the
equality polynomial is the cube weight of its rank.

## Main statements

* `flagColumnsMatch_of_placed`: the early partition over the committed table matches the
  committed corners.
* `equalityWeight_vertexPoint_eq_cubeWeight`: the equality weight at a vertex is the cube
  weight of its rank.
* `cubeSum_groupFlagsClaim`: the member's cube sum is the corner's group-flags sum.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier Verifier.Transcript MvPolynomial
open Reduce.Ports (vertexIndex vertexPoint equalityWeight cube_eval eval_column eval_equality
  Vertex)
open Reduce.Ports.Ported (keccakGroupFlagsSum keccakFlagProduct keccakFlagBit cornerPortTable
  EarlyPartition KeccakLinkInputs KeccakEarlyShape KeccakEarlyDraws keccakEarlyPartition
  cornerFlagCell ViewReadsFlagCells sum_vertexIndex vertexIndex_eq)
open Records.PublicTiles (prefixSum cubeWeight)
open Spec.Full.Epoch1 (Shape)
open Composition.Full (committedCorners committedKeccakRecords committedBundle)
open BinaryJoltQed.Piop.Keccak.Link (CornerRecords cornerLog LocalLogsOf)
open BinaryJoltQed.Piop.Ledger.Full (KeccakShape)

/-- **Moving a vertex along an equality of widths keeps its rank.** -/
theorem vertexIndex_cast {a b : ℕ} (h : a = b) (x : Vertex a) :
    vertexIndex (h ▸ x) = vertexIndex x := by
  subst h
  rfl

variable {logT : ℕ}

/-- **The early partition over the committed table matches the committed corners.**

How to read it. The partition is the Keccak early link's partition over the committed table of
$2^{\log T}$ cycles. Its flag columns are the flag bits of corner `c` of `committedCorners`.

Which clause comes from where. The column clause is
`KeccakLinkInputs.flagColumn_eq_keccakFlagBit`, at every oracle data. The width clause is the
premise `bits`.

Why each premise is there. `bits`: the link's record bits are the corner's local log, a fact of
the link's shape. `placed`: the link's flag cells are corner `c`'s. `readsFlags`: the view reads
those cells from the committed sheets at every data. `admittedShape` and `hlogs` build the
committed corners.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/claims.rs::link_claims`,
`crates/binary-jolt-verifier/src/stages/link/keccak_port/shape.rs::KeccakPortShape::cell` -/
theorem flagColumnsMatch_of_placed {s : Shape} (admittedShape : s.IndexCompatible)
    {keccak : KeccakShape} (hlogs : LocalLogsOf keccak s.records)
    {view : Reduce.Cycles.SizedTable logT (committedBundle s)} {shape : KeccakEarlyShape}
    (inputs : KeccakLinkInputs view shape) (draws : KeccakEarlyDraws shape)
    (c : Fin keccak.partitions.length) (bits : inputs.recordBits = cornerLog keccak c)
    (placed : inputs.flagCell = cornerFlagCell s keccak c logT view.logCommittedSheets)
    (readsFlags : ∀ data, ViewReadsFlagCells keccak c view data) :
    FlagColumnsMatch (keccakEarlyPartition shape draws inputs.link)
      (committedCorners admittedShape hlogs (committedKeccakRecords (keccak := keccak))) c := by
  refine ⟨bits, fun data f x => (inputs.flagColumn_eq_keccakFlagBit admittedShape hlogs c placed
    draws data (readsFlags data) f x).trans ?_⟩
  exact congrArg _ (vertexIndex_cast bits x).symm

/-- **The equality weight at a vertex is the cube weight of its rank**:
$\mathrm{eq}(r, x) = \prod_k (r_k \text{ or } 1 - r_k)$, by the bits of $x$.

Why it holds. The field has characteristic two. So $1 + r + 0 = 1 - r$ and $1 + r + 1 = r$. -/
theorem equalityWeight_vertexPoint_eq_cubeWeight {n : ℕ} (r : Fin n → F128) (x : Vertex n) :
    equalityWeight r (vertexPoint x) = cubeWeight r (vertexIndex x) := by
  unfold equalityWeight Protocol.eq cubeWeight vertexPoint
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [vertexIndex_eq, testBit_finFunctionFinEquiv]
  generalize x k = bit
  fin_cases bit
  · simp [CharTwo.sub_eq_add]
  · simp only [Fin.mk_one, decide_true, ite_true, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [add_comm, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

variable {O : OracleBundle} {keccak : KeccakShape}
  {entries : _root_.BinaryJoltQed.Full.Epoch1.RecordEntries}

/-- **The `GroupFlags` member's cube sum is the corner's group-flags sum.**

How to read it. The left side is
$\sum_{x \in \{0,1\}^m} \rho \cdot \mathrm{eq}(r, x) \cdot Fl_1(x) \cdot Fl_0(x)$ over the
partition's columns. The right side is `keccakGroupFlagsSum` of corner `c`'s committed table,
with the partition's prefix coefficient and record point.

Why the premise is there. `matched` makes the partition's flag columns the corner's flag bits.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/members.rs::members` -/
theorem cubeSum_groupFlagsClaim {P : EarlyPartition O}
    {corner : O.Data → CornerRecords keccak entries} {c : Fin keccak.partitions.length}
    (matched : FlagColumnsMatch P corner c) (data : O.Data) :
    Hosted.cubeSum (P.groupFlagsClaim.member.summand data) =
      keccakGroupFlagsSum (cornerPortTable (corner data) c) P.recordBits P.prefixCoefficient
        P.linkPoint := by
  obtain ⟨bits, columns⟩ := matched
  change Hosted.cubeSum (P.termsSummand P.groupFlagsTerms data) = _
  unfold keccakGroupFlagsSum prefixSum
  rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range, ← sum_vertexIndex (n := P.recordBits)
    (fun k => P.prefixCoefficient *
      (cubeWeight P.linkPoint k * keccakFlagProduct (cornerPortTable (corner data) c) k)),
    cube_eval]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [EarlyPartition.termsSummand, EarlyPartition.groupFlagsTerms, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil, add_zero, mul_one,
    EarlyPartition.columnPolynomial, map_mul, eval_C, eval_column, eval_equality, columns,
    vertexIndex_cast, equalityWeight_vertexPoint_eq_cubeWeight, keccakFlagProduct]

end BinaryJoltQed.Piop.Binary
