import BinaryJoltQed.Piop.Binary.Proofs.PortExit.Committed
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Keccak.GroupFlagsDraw
import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.Link.Early

/-!
# The group-flags acceptance of the port exit, from the soundness step of the draw

The port exit takes `GroupFlagsAccepted`: for each corner some draw passes the `GroupFlags`
check and is not bad. This file shows that this says exactly that the flags of every corner are
clear (`KeccakFlagsClear`). That is the state from which `groupFlags_checked` makes the draw
sound. So a certificate of the Keccak link that ends in the draw step gives the premise, except
with the draw's price.

One link is still missing. The Keccak link's `GroupFlags` member reads the early partition's
output columns, not the corner table. `FlagColumnsMatch` states that the two agree at each flag.

## Main definitions

* `FlagColumnsMatch`: the early partition's flag columns are the corner table's flag bits.

## Main statements

* `groupFlagsAccepted_iff_clear`: the acceptance holds exactly when every corner's flags are
  clear.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier.Transcript
open Reduce.Ports (vertexIndex)
open Reduce.Ports.Ported (keccakGroupFlagsSum KeccakGroupFlagsMiss KeccakFlagsClear
  keccakFlagBit cornerPortTable flagsClear_or_miss_of_sum EarlyPartition)
open BinaryJoltQed.Piop.Keccak.Link (CornerRecords cornerLog)
open BinaryJoltQed.Piop.Ledger.Full (KeccakShape)

variable {O : OracleBundle} {keccak : KeccakShape}
  {entries : _root_.BinaryJoltQed.Full.Epoch1.RecordEntries}

/-- **Clear flags make every draw pass.** With no row that sets both flags, the sum is zero
and no draw is bad. -/
theorem groupFlagsAccepted_of_clear {corner : O.Data → CornerRecords keccak entries}
    {data : O.Data}
    (clear : ∀ c, KeccakFlagsClear (cornerPortTable (corner data) c) (cornerLog keccak c)) :
    GroupFlagsAccepted corner data := by
  intro c
  refine ⟨0, 0, by simp [keccakGroupFlagsSum], fun miss => ?_⟩
  obtain ⟨k, hk, hne⟩ := miss.1
  exact hne (clear c k hk)

/-- **The group-flags acceptance holds exactly when every corner's flags are clear.**

How to read it. The left side is the premise of the port exit. The right side is the state of
`groupFlags_checked` at each corner. So the draw step's certificate, with its price
$(m + 1)/|F|$ per corner, is what gives the premise. -/
theorem groupFlagsAccepted_iff_clear {corner : O.Data → CornerRecords keccak entries}
    {data : O.Data} :
    GroupFlagsAccepted corner data ↔
      ∀ c, KeccakFlagsClear (cornerPortTable (corner data) c) (cornerLog keccak c) := by
  refine ⟨fun accepted c => ?_, groupFlagsAccepted_of_clear⟩
  obtain ⟨rho, r, sum, hit⟩ := accepted c
  exact (flagsClear_or_miss_of_sum sum).resolve_right hit

/-- **The early partition's flag columns are the corner table's flag bits.** The partition has
the corner's record bits, and at each record `x` its output column at the wire position of
$Fl_f$ is the flag bit $Fl_f$ of row `x` of the corner's committed table.

Why it is a named statement. Lean's early partition takes its columns as an input. The
`GroupFlags` member's sum is $\sum_x p \cdot \mathrm{eq}(r, x) \cdot Fl_1(x) \cdot Fl_0(x)$
over these columns. With this statement that sum is `keccakGroupFlagsSum` of the corner table.

`crates/binary-jolt-verifier/src/stages/link/keccak_port/link/members.rs::members`,
`crates/binary-jolt-verifier/src/stages/link/keccak_port/shape.rs::FLAG_BITS` -/
def FlagColumnsMatch (P : EarlyPartition O) (corner : O.Data → CornerRecords keccak entries)
    (c : Fin keccak.partitions.length) : Prop :=
  ∃ bits : P.recordBits = cornerLog keccak c, ∀ data f x,
    P.column data (P.flag f) x =
      keccakFlagBit (cornerPortTable (corner data) c) f (vertexIndex (bits ▸ x))

end BinaryJoltQed.Piop.Binary
