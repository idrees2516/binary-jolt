import BinaryJoltQed.Piop.Keccak.Link.Proofs.PostState
import BinaryJoltQed.Piop.Keccak.Link.Proofs.CommittedStarts

/-!
# The GKR's tables read from the records and the RAM

Rust never commits the Keccak GKR's tables. The verifier reduces the GKR's input openings to the
pre-state RAM endpoints and the routed checkpoint claims, and adds the dead checkpoint at the
unallocated instances itself (`crates/binary-jolt-verifier/src/stages/link/keccak.rs:406-474`,
`Routing::finish`). It reduces the claimed output lanes to the post-state RAM endpoints, and adds
the dead output with its own padding factor
(`crates/binary-jolt-verifier/src/stages/link/keccak/ram.rs::RamGatherPoint::output`).

So the tables the GKR speaks about are those that these reductions read, not data a prover
chooses. This module defines them from the records and the RAM: segment 0 is read from the RAM
(`CornerRecords.inputStates`), segment 1 from the committed checkpoints
(`CornerRecords.checkpointStates`), and the output table holds the words the post-state
endpoint reads (`CornerRecords.outputWord`). It proves that the output table so defined meets
`OutputTableWritten`, and gives the tables as a view of the host's data.

## Main definitions

* `CornerRecords.readTables`: the GKR's segment starts and output table read from the records.
* `CornerRecords.readView`: the same tables as a view of any host bundle.

## Main statements

* `CornerRecords.readTables_written`: the output table read from the records holds the words of
  `CornerRecords.outputWord`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak.Link

open Interactive
open Ledger.Full (KeccakShape)
open Ports (Ram)
open Verifier.Transcript (F128)
open Piop.Keccak (KeccakTables keccakTables position)
open BinaryJoltQed.Full.Epoch1 (RecordEntries)

variable {keccak : KeccakShape} {entries : RecordEntries}

/-- **The GKR's tables read from the records and the RAM.** The segment starts are segment 0
read from the RAM before each record's cycle and segment 1 from the committed checkpoints. At
instance `j + 2^ℓ c` of an occupied corner `c`, with `ℓ` the number of low instance coordinates,
the output table holds `CornerRecords.outputWord` bit by bit on all 25 lanes. Every other output
instance holds the zero state.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:406-491` (`Routing::finish`) -/
def CornerRecords.readTables (g : CornerRecords keccak entries) (ramAt : ℕ → Ram) :
    KeccakTables where
  start := g.checkpointStates (g.inputStates ramAt)
  outputs inst p :=
    if h : inst / 2 ^ keccak.low < keccak.partitions.length then
      if (g.outputWord ramAt ⟨inst / 2 ^ keccak.low, h⟩ (inst % 2 ^ keccak.low)
          (p.val / 64)).getLsbD (p.val % 64) then 1 else 0
    else 0

/-- **The output table read from the records holds the post-state endpoint's words.** -/
theorem CornerRecords.readTables_written (g : CornerRecords keccak entries) (ramAt : ℕ → Ram) :
    OutputTableWritten g ramAt (g.readTables ramAt) := by
  intro c j hj ℓ _ z
  have hq : (j + 2 ^ keccak.low * c.val) / 2 ^ keccak.low = c.val := by
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hj, Nat.zero_add]
  have hr : (j + 2 ^ keccak.low * c.val) % 2 ^ keccak.low = j := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  have hl : (64 * ℓ.val + z.val) / 64 = ℓ.val := by omega
  have hz : (64 * ℓ.val + z.val) % 64 = z.val := by omega
  simp only [CornerRecords.readTables, position, hq, hr, hl, hz, c.isLt, ↓reduceDIte, Fin.eta]

/-- **The tables read from the records, as a view of the host's data.** The view is the same at
every host datum: the tables are fixed by the records and the RAM history, and the view answers
each query by the multilinear extension of those tables, with no query to the host. -/
def CornerRecords.readView (O : OracleBundle) (g : CornerRecords keccak entries)
    (ramAt : ℕ → Ram) : OracleMap O (keccakTables (gkrShape keccak) F128) where
  f _ := g.readTables ramAt
  impl := ⟨fun q => (pure ((keccakTables (gkrShape keccak) F128).answer (g.readTables ramAt) q) :
    OracleComp O.spec _)⟩
  law _ _ := simulateQ_pure _ _

end BinaryJoltQed.Piop.Keccak.Link
