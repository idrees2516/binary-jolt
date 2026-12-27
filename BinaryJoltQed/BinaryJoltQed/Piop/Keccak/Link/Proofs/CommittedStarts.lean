import BinaryJoltQed.Piop.Keccak.Link.Proofs.CheckpointOpenings

/-!
# The GKR's segment starts built from the committed checkpoints

Rust never commits the GKR's boundary table. `checkpointSideOpened_of_claims` therefore takes
the layout of segment 1 as a premise (`CheckpointLayout`). This module builds segment 1 from
the committed checkpoint columns and proves the layout for the built table. Every other
instance and segment comes from a given table `base`.

Why the GKR's soundness applies to the built table: it bounds acceptance for any fixed table
of starts. The built table is a function of the supplied records `g.records` and of `base`.
Suppose the records are the committed checkpoint columns. The commitments precede the GKR's
challenges in the transcript. So the table is fixed before those challenges whenever `base` is.
That the records are the committed columns is a separate premise, which this module does not
prove.

Why segment 0 stays in `base`: Rust does not open the input states from a Keccak column. It
hands the input target to a gather of the RAM before each call
(`crates/binary-jolt-verifier/src/stages/link/keccak.rs:433-437`, `Routing::finish`).

## Main definitions

* `CornerRecords.checkpointState`: the state of one committed checkpoint.
* `CornerRecords.checkpointStates`: segment starts with segment 1 built from the checkpoints.

## Main statements

* `CornerRecords.checkpointLayout_checkpointStates`: the built starts follow the layout.
* `CornerRecords.checkpointStates_of_ne_one`: off segment 1 the built starts are `base`.
* `checkedCheckpoints_of_committed`: the checkpoint claims give `CheckedCheckpoints` on the
  built starts, with no layout premise.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak.Link

open Ledger.Full (KeccakShape)
open Verifier.Transcript (F128)
open Piop.Keccak (States bitValue position)
open BinaryJoltQed.Full.Epoch1 (RecordEntries)

variable {entries : RecordEntries}

/-- **The state of corner `c`'s checkpoint at record `j`**: bit `z` of lane `l` is bit `z` of
`CornerRecords.checkpointWord c j l`, at position $64 l + z$.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:334`, `Routing::checkpoint_claim` -/
def CornerRecords.checkpointState {keccak : KeccakShape} (g : CornerRecords keccak entries)
    (c : Fin keccak.partitions.length) (j : ℕ) : Piop.Keccak.BitState := fun p =>
  if (g.checkpointWord c j ⟨p.val / 64, by omega⟩).getLsbD (p.val % 64) then 1 else 0

/-- **The GKR's segment starts with segment 1 built from the committed checkpoints.** Instance
`j + 2^ℓ c` of segment 1, for an occupied corner `c`, holds
`CornerRecords.checkpointState c j`. Here `ℓ` is the number of low instance coordinates. Every
other instance and segment comes from `base`.

How to read it: the table depends only on the committed checkpoint columns and on `base`.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:334`, `Routing::checkpoint_claim` -/
def CornerRecords.checkpointStates {keccak : KeccakShape} (g : CornerRecords keccak entries)
    (base : States) : States := fun inst m =>
  if h : m = 1 ∧ inst / 2 ^ keccak.low < keccak.partitions.length then
    g.checkpointState ⟨inst / 2 ^ keccak.low, h.2⟩ (inst % 2 ^ keccak.low)
  else base inst m

/-- Bit `z` of lane `l` of a checkpoint state is bit `z` of the checkpoint word of lane `l`. -/
private theorem CornerRecords.bitValue_checkpointState {keccak : KeccakShape}
    (g : CornerRecords keccak entries) (c : Fin keccak.partitions.length) (j : ℕ) (l : Fin 25)
    (z : Fin 64) :
    (bitValue (g.checkpointState c j (position l z)) : F128) =
      bitOf (g.checkpointWord c j l) z.val := by
  have hq : (64 * l.val + z.val) / 64 = l.val := by omega
  have hr : (64 * l.val + z.val) % 64 = z.val := by omega
  simp only [CornerRecords.checkpointState, position, hq, hr, Fin.eta]
  by_cases hb : (g.checkpointWord c j l).getLsbD z.val <;> simp [hb, bitValue, bitOf]

/-- Instance `j + 2^ℓ c` of segment 1 is corner `c`'s checkpoint state at record `j`. -/
private theorem CornerRecords.checkpointStates_corner {keccak : KeccakShape}
    (g : CornerRecords keccak entries) (base : States) (c : Fin keccak.partitions.length)
    {j : ℕ} (hj : j < 2 ^ keccak.low) :
    g.checkpointStates base (j + 2 ^ keccak.low * c.val) 1 = g.checkpointState c j := by
  have hq : (j + 2 ^ keccak.low * c.val) / 2 ^ keccak.low = c.val := by
    rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hj, Nat.zero_add]
  have hr : (j + 2 ^ keccak.low * c.val) % 2 ^ keccak.low = j := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
  unfold CornerRecords.checkpointStates
  rw [dite_eq_left ⟨rfl, by rw [hq]; exact c.isLt⟩]
  exact congrArg₂ g.checkpointState (Fin.ext hq) hr

/-- **The built starts follow the checkpoint layout**, for every `base`.

How to read it: with `start := g.checkpointStates base`, the premise `CheckpointLayout` of
`checkpointSideOpened_of_claims` holds by construction.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:334`, `Routing::checkpoint_claim` -/
theorem CornerRecords.checkpointLayout_checkpointStates {keccak : KeccakShape}
    (g : CornerRecords keccak entries) (base : States) :
    CheckpointLayout g (g.checkpointStates base) := by
  intro c j hj l z
  rw [CornerRecords.checkpointStates_corner g base c hj,
    CornerRecords.bitValue_checkpointState g]

/-- **Off segment 1 the built starts are `base`**: in particular segment 0 is `base`'s. -/
theorem CornerRecords.checkpointStates_of_ne_one {keccak : KeccakShape}
    (g : CornerRecords keccak entries) (base : States) (inst : ℕ) {m : ℕ} (hm : m ≠ 1) :
    g.checkpointStates base inst m = base inst m :=
  dite_eq_right fun h => hm h.1

/-- **The checkpoint claims certify both checkpoint sides on the built starts**, with no layout
premise. The GKR's segment starts are `g.checkpointStates base`.

Why each premise: `nonempty`, `middle` and `inputs` are as in `checkedCheckpoints_of_claims`.
`CornerRecords.checkpointLayout_checkpointStates` supplies the layout.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:460-462`, `Routing::finish` -/
theorem checkedCheckpoints_of_committed {keccak : KeccakShape}
    {claims : Piop.Keccak.Claims (gkrShape keccak) F128} (split : CheckedSplit keccak claims)
    (g : CornerRecords keccak entries) (base : States) (nonempty : keccak.partitions ≠ [])
    (middle : CheckpointClaimsHold g (boundaryPoint split.middle) split.targets.middle)
    (inputs : CheckpointClaimsHold g (boundaryPoint claims.inputs) split.targets.inputs) :
    CheckedCheckpoints keccak split (g.checkpointStates base) :=
  checkedCheckpoints_of_claims split g _ nonempty
    (CornerRecords.checkpointLayout_checkpointStates g base) middle inputs

end BinaryJoltQed.Piop.Keccak.Link
