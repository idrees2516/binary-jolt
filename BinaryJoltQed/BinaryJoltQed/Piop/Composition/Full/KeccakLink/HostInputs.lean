import BinaryJoltQed.Piop.Composition.Full.KeccakLink.CycleColumns
import BinaryJoltQed.Piop.Composition.Full.Spine.Draws

/-!
# The Keccak early link's inputs from the host's values

`cornerLinkInputs` takes the cycle point $r_3$, the partition's link draw and the link's values
as arguments. This file reads the cycle point from the full host's values at `memory.bytecode`,
and lists where each other input comes from. It ends with the premises that remain between the
early link modules and a checked early link.

## Where each input comes from

* The cycle point $r_3$: `BytecodeDraws.cyclePoint`. Rust passes the router cycle stage's $r_3$
  to the early link inside `memory.bytecode`
  (`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`, `:124`, `keccak_port_link`).
* The link draw `KeccakEarlyDraws`: $\rho$, the prefix coefficient and each chunk's
  `MirrorCoefficients`, which the link draws in its own parameter block
  (`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::KeccakPortShape::draw_link`;
  `crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::parse_link_draws`).
  `Spine.KeccakReduceEnd.hostLinkDraws` reads it from the host's `Spine.KeccakLinkDraw`. The aux
  reads take its padding coefficients $\beta''_u$, and the mirror certificate's constant takes its
  mirror coefficients $\beta_u$ at $r_3$ (`keccakMirrorConstant`).
* `KeccakLinkValues.linkPoint`, `lane`, `weightInputs`, `count` and `linkValue`: the fields of
  the partition's `Spine.KeccakFlagLink`, the router cycle stage's flag link draws `r_link` and
  `lane` and its values `weights`, `count` and `z_link`
  (`crates/binary-jolt-verifier/src/claims/router_cycle/ports.rs::FlagLinkDraw`;
  `crates/binary-jolt-verifier/src/stages/router/cycles/ports/values.rs::FlagLinkValues`).
* `KeccakLinkValues.address`: `Spine.KeccakPartitionLink.address`, which the prover sends with the
  early record proof
  (`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::KeccakPortRecordProof`).

`Spine.KeccakReduceEnd.hostLinkValues` assembles `KeccakLinkValues` from these records, and
`Spine.KeccakReduceEnd.hostEarlyEndpoint` builds the partition's early endpoint.

## What remains between these modules and a checked early link

* `ViewReadsFlagCells`: the view reads the corner's flag cells. The host table
  (`Cycles.SizedTable`) should supply it.
* The deferred families' claims need no premise. The model keeps each family's `values`, as
  production does (`DeferredFamily`, `orderedFamilyClaims_values`).
* `member`, `passed`, `holds`, `registered`, `familySize_eq`, `family_eq` of `RoutedFamily.lean`:
  the Keccak link stage, the verifier run, the cycle reduction's soundness and the builder of
  `Cycles.Upstream` supply them, as that file says.
* The padding pieces sum to the full padding read (`cyclePaddingPieces_weights_sum`), with no
  further premise.
* The cycle and mirrored columns at a record vertex need no premise beyond the record's
  indicators: `cornerLinkInputs_cycleColumn` and `cornerLinkInputs_mirrorColumn` give them as the
  aux reads on the record's indicators of the chunk. Where those indicators are one-hot for the
  digit $v$, the columns are $\mathrm{eq}(r_u, v)$ and the equality weight of the reflected digit
  (`cornerLinkInputs_cycleColumn_oneHot`, `cornerLinkInputs_mirrorColumn_oneHot`). The record's
  mirror check at $r_3$ forces one-hot indicators except on few points $r_3$
  (`card_cornerMirrorHolds_le`). No theorem yet derives that mirror check from the accepted sum
  of the `OneHot` member: it needs the port batch's sumcheck at `memory.bytecode`, the zero check
  over $r_{\mathrm{link}}$ and the separation by the mirror coefficients.

## Main definitions

* `hostLinkInputs`: the link's inputs for a corner, over the table at the shape's $\log T$, with
  $r_3$ from the host.

## Main statements

* `hostLinkInputs_reads`: the aux reads are those `link_reads` computes at the host's $r_3$.
* `hostLinkInputs_padding_sum`: the padding reads of the blocks sum to the full padding read.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier Verifier.Transcript
open Spec.Full.Epoch1 (Shape)
open Composition.Full (committedBundle)
open BinaryJoltQed.Piop.Keccak.Link (cornerCapacity)
open Ledger.Full (KeccakShape)
open _root_.BinaryJoltQed.Piop.Composition.Full.Spine (BytecodeDraws)

/-- **The Keccak early link's inputs for corner `c`, with $r_3$ from the host.**

How to read it. `view` is the committed table at the shape's $\log T$, as the full host's table
is. `draws` are the host's values at `memory.bytecode`. `linkDraws` is the partition's draw in the
link's parameter block. `values` holds the sent values and the record point.

`crates/binary-jolt-verifier/src/statement/keccak.rs:131` (`keccak_port_link`) -/
def hostLinkInputs (s : Shape) (keccak : KeccakShape) (c : Fin keccak.partitions.length)
    (view : Cycles.SizedTable s.core.logT (committedBundle s)) (draws : BytecodeDraws s)
    (linkDraws : KeccakEarlyDraws (keccakCycleShape s.core.logT))
    (values : KeccakLinkValues (keccakRecordBits (cornerCapacity keccak s.records c))) :
    KeccakLinkInputs view (keccakCycleShape s.core.logT) :=
  cornerLinkInputs s keccak c view draws.cyclePoint linkDraws values

variable (s : Shape) (keccak : KeccakShape) (c : Fin keccak.partitions.length)
  (view : Cycles.SizedTable s.core.logT (committedBundle s)) (draws : BytecodeDraws s)
  (linkDraws : KeccakEarlyDraws (keccakCycleShape s.core.logT))
  (values : KeccakLinkValues (keccakRecordBits (cornerCapacity keccak s.records c)))

/-- **The aux reads are those `link_reads` computes at the host's $r_3$.** -/
theorem hostLinkInputs_reads :
    (hostLinkInputs s keccak c view draws linkDraws values).reads =
      keccakCycleReads draws.cyclePoint linkDraws :=
  rfl

/-- **The padding reads of the blocks sum to the full padding read.** On every layout column, the
weights of the link's padding outputs add up to the weight of $G$. -/
theorem hostLinkInputs_padding_sum (column : ℕ) :
    ∑ b, ((hostLinkInputs s keccak c view draws linkDraws values).reads.padding b).weights column =
      (cycleFullPaddingRead s.core.logT linkDraws.padding).weights column :=
  cyclePaddingPieces_weights_sum s.core.logT linkDraws.padding column

end BinaryJoltQed.Piop.Reduce.Ports.Ported
