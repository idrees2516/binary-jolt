import BinaryJoltQed.Piop.Binary.Defs.ReflectedWords
import BinaryJoltQed.Piop.Memory.Read.Defs.Pair

/-!
# The tag and reflected openings are the pair bit and the paired register

The memory read batch with register pairs opens `Tag` and the three high reads `Rs1Hi`,
`Rs2Hi`, `RdHiPre`. Its tag table is a parameter (`Memory.Read.PairReads.tag`). This file shows
that, under the facts Rust uses, these openings are the tables of `Defs/ReflectedWords.lean`.

* **The tag.** Rust's bytecode read checks the `Tag` opening against the fetched row's pair
  bit. So the tag table is `pairTag`. At a cycle that fetches row `k`, it is that row's bit.
* **The reflected reads.** Rust opens each register selector at the register point with its
  low bit flipped. With the tag `pairTag` and the register state with pair writes, the read
  batch's true high reads are the extensions of `reflectedRead`. At a cycle that fetches a row
  whose slot names register `b`, the reflected read is the state of `b ^^^ 1`, gated by the
  row's pair bit. On a pair row `b` is even, so `b ^^^ 1 = b + 1`.

## Main definitions

* `FetchesRow`: cycle `j` fetches program row `k`.
* `registerSlot`: the public selector of `Rs1`, `Rs2` or `Rd` of a program row.

## Main statements

* `pairTag_of_fetchesRow`, `registerRead_of_fetchesRow`, `reflectedRead_of_fetchesRow`: the
  tag and the reads at a cycle that fetches a known row.
* `pairedRegister_val_of_even`: the partner of an even register is the next register.
* `pairRegisterState_eq_pairState`, `highReadTable_eq_reflectedRead`,
  `trueHighReads_eq_reflectedRead`, `pairTrueValues_tag`: the read batch's state, high reads
  and tag opening are the tables here.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Protocol.Tables (PublicRows logKRam logKBytecode ofBool)
open Protocol.EvalContext (mleAt)
open Verifier.Transcript (F128)

/-! ### The partner register -/

/-- Flipping bit zero twice gives the register back. -/
theorem pairedRegister_pairedRegister (u : Fin 32) : pairedRegister (pairedRegister u) = u := by
  revert u
  decide

/-- `u` is the partner of `b` exactly when `b` is the partner of `u`. -/
theorem pairedRegister_eq_iff {u b : Fin 32} : pairedRegister u = b ↔ u = pairedRegister b := by
  constructor
  · rintro rfl
    exact (pairedRegister_pairedRegister u).symm
  · rintro rfl
    exact pairedRegister_pairedRegister b

/-- **The partner of an even register is the next register.** Rust admits a pair row only when
each of its registers is even, so the high word of base register `2t` is register `2t + 1`.
`crates/binary-jolt-arith/src/bytecode/lower.rs::family_row` -/
theorem pairedRegister_val_of_even {b : Fin 32} (hEven : b.val % 2 = 0) :
    (pairedRegister b).val = b.val + 1 := by
  revert b
  decide

/-- **The read batch's partner register is `pairedRegister`.** Both flip bit zero. -/
theorem partnerRegister_eq_pairedRegister : Memory.Read.partnerRegister = pairedRegister :=
  rfl

/-! ### The tag and reads at a cycle that fetches a known row -/

section Fetch

variable {R : Type*} [CommRing R] {T : ℕ} (cfg : Bytecode.Configuration)
  {widths : Protocol.Layout.ChunkWidths} {bits : Fin T → Fin 256 → R}
  (pub : PublicRows (logKRam widths) (logKBytecode widths)) (high : Fin 64 → Fin T → R)

/-- **Cycle `j` fetches program row `k`**: the bytecode address selector of cycle `j` is the
indicator of `k`.

Why it is a premise: on a Boolean trace whose bytecode chunks are one-hot at `j`, it holds for
the row index read from the chunks (`Protocol.Tables.bcRa_oneHot`). -/
def FetchesRow (widths : Protocol.Layout.ChunkWidths) (bits : Fin T → Fin 256 → R) (j : Fin T)
    (k : Fin (2 ^ logKBytecode widths)) : Prop :=
  ∀ k', Protocol.Tables.bcRa widths bits k' j = if k' = k then 1 else 0

/-- **The public register selector of a row**: whether row `k` names register `u` in slot `r`,
for `Rs1` (`r = 0`), `Rs2` (`r = 1`) and `Rd` (`r = 2`). -/
def registerSlot (r : Fin 3) (k : Fin (2 ^ logKBytecode widths)) (u : Fin 32) : Bool :=
  ![pub.rs1Ra k, pub.rs2Ra k, pub.rdWa k] r u

variable {cfg pub}

/-- A fetch at a cycle that fetches row `k` is the value at `k`. -/
theorem fetch_of_fetchesRow {j : Fin T} {k : Fin (2 ^ logKBytecode widths)}
    (h : FetchesRow widths bits j k) (f : Fin (2 ^ logKBytecode widths) → R) :
    Protocol.Tables.fetch widths bits f j = f k := by
  rw [Protocol.Tables.fetch, Finset.sum_eq_single k
    (fun k' _ hk' => by simp [h k', hk']) (by simp), h k]
  simp

/-- **The tag at a cycle is the fetched row's pair bit.** This is the value Rust's bytecode read
checks the `Tag` opening against.
`crates/binary-jolt-verifier/src/claims/bytecode_read.rs::BytecodeConsumer::producer`,
`crates/binary-jolt-verifier/src/public/bytecode.rs::BytecodeWeights::row_parts` -/
theorem pairTag_of_fetchesRow {j : Fin T} {k : Fin (2 ^ logKBytecode widths)}
    (h : FetchesRow widths bits j k) :
    pairTag cfg widths bits pub j = ofBool (Protocol.Configured.rowPair cfg pub k) :=
  fetch_of_fetchesRow h _

/-- The register selectors at a cycle that fetches row `k` are the row's public selectors. -/
theorem registerSelector_of_fetchesRow {j : Fin T} {k : Fin (2 ^ logKBytecode widths)}
    (h : FetchesRow widths bits j k) (r : Fin 3) (u : Fin 32) :
    registerSelector widths bits pub r u j = ofBool (registerSlot pub r k u) := by
  fin_cases r
  · exact fetch_of_fetchesRow h _
  · exact fetch_of_fetchesRow h _
  · exact fetch_of_fetchesRow h _

/-- **An ordinary register read at a cycle that fetches a row is the named register's state.**

Why the premises: `h` says cycle `j` fetches row `k`. `hSlot` says row `k` names register `b`
in slot `r` and no other register. -/
theorem registerRead_of_fetchesRow {j : Fin T} {k : Fin (2 ^ logKBytecode widths)}
    (h : FetchesRow widths bits j k) {r : Fin 3} {b : Fin 32}
    (hSlot : ∀ u, registerSlot pub r k u = decide (u = b)) (i : Fin 64) :
    registerRead widths bits pub high r i j = pairState widths bits pub high b i j := by
  simp only [registerRead, registerSelector_of_fetchesRow h, hSlot, ofBool, decide_eq_true_eq,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- **A reflected read at a cycle that fetches a row is the partner's state, gated by the row's
pair bit.** Rust's reflected selector adds the selector weight of register `u ^^^ 1` to `u`.

Why the premises: as for `registerRead_of_fetchesRow`. On a pair row, `b` is even
(`pairedRegister_val_of_even`), so the partner is register `b + 1`.
`crates/binary-jolt-verifier/src/public/bytecode.rs::BytecodeWeights::with_lift`,
`crates/binary-jolt-verifier/src/points.rs::reflect_register` -/
theorem reflectedRead_of_fetchesRow {j : Fin T} {k : Fin (2 ^ logKBytecode widths)}
    (h : FetchesRow widths bits j k) {r : Fin 3} {b : Fin 32}
    (hSlot : ∀ u, registerSlot pub r k u = decide (u = b)) (i : Fin 64) :
    reflectedRead cfg widths bits pub high r i j =
      ofBool (Protocol.Configured.rowPair cfg pub k) *
        pairState widths bits pub high (pairedRegister b) i j := by
  have hSel : ∀ u, reflectedSelector widths bits pub r u j =
      if u = pairedRegister b then 1 else 0 := by
    intro u
    rw [reflectedSelector, registerSelector_of_fetchesRow h, hSlot]
    simp only [ofBool, decide_eq_true_eq, pairedRegister_eq_iff]
  simp only [reflectedRead, hSel, pairTag_of_fetchesRow h, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

end Fetch

/-! ### The read batch's openings -/

section ReadBatch

variable (cfg : Bytecode.Configuration) {T : ℕ} (widths : Protocol.Layout.ChunkWidths)
  (bits : Fin T → Fin 256 → F128) (pub : PublicRows (logKRam widths) (logKBytecode widths))
  (high : Fin 64 → Fin T → F128)

/-- **The read batch's register state is the pair state.** `Memory.Read.pairRegisterState` and
`pairState` are the same sum, over the read batch's trace table. -/
theorem pairRegisterState_eq_pairState (config : Memory.Read.ReadConfig)
    (readBits : Memory.Read.ReadBits config) (increments : Memory.Read.HighIncrements config.logT) :
    Memory.Read.pairRegisterState config readBits increments =
      pairState config.widths (Memory.Read.readFieldTable readBits) config.pub increments := by
  funext u i j
  simp only [Memory.Read.pairRegisterState, pairState, partnerRegister_eq_pairedRegister]

/-- **The read batch's high read table, with the tag `pairTag`, is `reflectedRead`.** -/
theorem highReadTable_eq_reflectedRead (r : Fin 3) :
    Memory.Read.highReadTable (pairTag cfg widths bits pub) (registerSelector widths bits pub r)
        (pairState widths bits pub high) =
      reflectedRead cfg widths bits pub high r := by
  funext i j
  simp only [Memory.Read.highReadTable, reflectedRead, reflectedSelector,
    partnerRegister_eq_pairedRegister, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by ring

/-- **The true high reads are the extensions of the reflected reads.** Take the read batch's
true values of `Rs1Hi`, `Rs2Hi` and `RdHiPre` at `(p, r₃)`, with the tag table `pairTag`. They
are the extensions of `reflectedRead` at the same point.

Why the tag premise is `pairTag`: Rust's bytecode read checks the `Tag` opening against the
fetched row's pair bit (`pairTag_of_fetchesRow`). The read batch takes the tag as a parameter.
`crates/binary-jolt-verifier/src/claims/registers_read_checking.rs::output_expression` -/
theorem trueHighReads_eq_reflectedRead (config : Memory.Read.ReadConfig)
    (readBits : Memory.Read.ReadBits config) (increments : Memory.Read.HighIncrements config.logT)
    (p : Fin 6 → F128) (r₃ : Fin config.logT → F128) (r : Fin 3) :
    Memory.Read.trueHighReads config readBits
        (pairTag cfg config.widths (Memory.Read.readFieldTable readBits) config.pub) increments
        p r₃ r =
      Memory.Read.twoPartValue (m := 6) p r₃
        (reflectedRead cfg config.widths (Memory.Read.readFieldTable readBits) config.pub
          increments r) := by
  rw [← highReadTable_eq_reflectedRead, ← pairRegisterState_eq_pairState]
  fin_cases r <;> rfl

/-- **The true tag opening is the extension of `pairTag`** at the cycle point, when the read
batch's tag table is `pairTag`.
`crates/binary-jolt-verifier/src/claims/bytecode_read.rs::BytecodeConsumer::row_value` -/
theorem pairTrueValues_tag (config : Memory.Read.ReadConfig)
    (readBits : Memory.Read.ReadBits config) (aRam : Fin config.logKRam → F128)
    (r₄ : Fin config.logT → F128) :
    (Memory.Read.pairTrueValues config readBits
        (pairTag cfg config.widths (Memory.Read.readFieldTable readBits) config.pub) aRam r₄).tag =
      mleAt r₄ (pairTag cfg config.widths (Memory.Read.readFieldTable readBits) config.pub) :=
  rfl

end ReadBatch

end BinaryJoltQed.Piop.Binary
