import BinaryJoltQed.Piop.Keccak.Link.Ram

/-!
# The RAM sources of the honest Keccak prover

The two Keccak RAM gathers pair their weights with two record tables per corner: the old word and
the increment at each pointer offset. The honest prover fills them from the records and the RAM
history. At record `r` the old table holds the port word in the RAM before the record's cycle.
On the written port the increment table holds the bits of the record's own increment. So the old
word plus the increment is the record's output word: its old word XOR its increment.

## Main definitions

* `honestOld`, `honestIncrement`: the two tables of one corner.
* `honestSources`: the tables of every corner, by provider number.

## Main statements

* `honestSources_old`: the old table holds each port lane's word before the record's cycle.
* `honestSources_new`: old plus increment holds the written lane's output word.

## Implementation notes

The RAM is a history `ramAt`, the RAM before each cycle, not one RAM for all records. Two calls
that touch the same words at different cycles read different values. A sponge that absorbs twice
into one state is the common case.

Both statements need the lane below the written port's width. Offset `port * width + lane`
names port `port` and lane `lane` only for such lanes. The endpoints use no other lanes.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak.Link

open Rv64i (Word)
open Ledger.Full (KeccakShape)
open Verifier.Transcript (F128)
open Router.Slots.Virtual (RamSources)

variable {bundle : Interactive.OracleBundle}

/-- **The honest old table of corner `c`.** Offset `off` names port `off / width` and lane
`off % width`, where `width` is the written port's word count. At record `r` and bit `b` it holds
bit `b` of that port word in the RAM before the record's cycle. `ramAt t` is the RAM before
cycle `t`.
`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs:131`, `PortFamily::plan_access` -/
def honestOld (keccak : KeccakShape)
    (records : Fin keccak.partitions.length → ℕ → Ports.KeccakPortRecord) (ramAt : ℕ → Ports.Ram)
    (c : Fin keccak.partitions.length) (off r b : ℕ) : F128 :=
  let p := cornerPartition keccak c
  bitOf (portWordAt p (records c r) (ramAt (records c r).cycle) (off / writerWords p)
    (off % writerWords p)) b

/-- **The honest increment table of corner `c`.** On the written port it holds the bits of the
record's own increment, the old word XOR the new word. It is zero on the other ports.
`crates/binary-jolt-verifier/src/stages/link/keccak_port/record.rs:51`, `KeccakPortRecord::place` -/
def honestIncrement (keccak : KeccakShape)
    (records : Fin keccak.partitions.length → ℕ → Ports.KeccakPortRecord)
    (c : Fin keccak.partitions.length) (off r b : ℕ) : F128 :=
  let p := cornerPartition keccak c
  if off / writerWords p = writerIndex p then
    bitOf (incrementWord (records c r) (off % writerWords p)) b
  else 0

/-- **The RAM sources of the honest prover**: provider `k` reads the tables of corner `k`. A
provider past the last corner reads zeros. The tables do not depend on the oracle data. -/
def honestSources (keccak : KeccakShape)
    (records : Fin keccak.partitions.length → ℕ → Ports.KeccakPortRecord)
    (ramAt : ℕ → Ports.Ram) : RamSources bundle where
  old _ k off r b :=
    if h : k < keccak.partitions.length then honestOld keccak records ramAt ⟨k, h⟩ off r b else 0
  increment _ k off r b :=
    if h : k < keccak.partitions.length then honestIncrement keccak records ⟨k, h⟩ off r b
    else 0

/-- Offset `port * width + lane` names port `port` and lane `lane` when the lane is below the
width. -/
theorem weightOffset_div_mod {width port lane : ℕ} (h : lane < width) :
    weightOffset width port lane / width = port ∧ weightOffset width port lane % width = lane := by
  have hw : 0 < width := lane.zero_le.trans_lt h
  rw [weightOffset, add_comm, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt h,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]
  exact ⟨zero_add _, rfl⟩

/-- **The honest old table holds the port words before the record's cycle.** At provider `c`,
the offset of port `port` and lane `lane`, record `r` and bit `b`, it is bit `b` of that port
word. The lane must lie below the written port's width. -/
theorem honestSources_old (keccak : KeccakShape)
    (records : Fin keccak.partitions.length → ℕ → Ports.KeccakPortRecord)
    (ramAt : ℕ → Ports.Ram) (data : bundle.Data) (c : Fin keccak.partitions.length)
    (port lane r b : ℕ) (hlane : lane < writerWords (cornerPartition keccak c)) :
    (honestSources (bundle := bundle) keccak records ramAt).old data c.val
        (weightOffset (writerWords (cornerPartition keccak c)) port lane) r b =
      bitOf (portWordAt (cornerPartition keccak c) (records c r) (ramAt (records c r).cycle)
        port lane) b := by
  obtain ⟨hdiv, hmod⟩ := weightOffset_div_mod (port := port) hlane
  simp only [honestSources, c.isLt, ↓reduceDIte, Fin.eta, honestOld, hdiv, hmod]

/-- In characteristic two, a bit of an XOR is the sum of the bits. -/
theorem bitOf_xor (x y : Word) (b : ℕ) : bitOf (x ^^^ y) b = bitOf x b + bitOf y b := by
  unfold bitOf
  rw [BitVec.getLsbD_xor]
  cases x.getLsbD b <;> cases y.getLsbD b <;> simp [CharTwo.add_self_eq_zero]

/-- **Old plus increment holds the written port's output words.** At provider `c`, the offset of
the written port's lane `lane`, record `r` and bit `b`, the sum is bit `b` of the old word before
the record's cycle XOR the record's own increment. The lane must lie below the written port's
width. -/
theorem honestSources_new (keccak : KeccakShape)
    (records : Fin keccak.partitions.length → ℕ → Ports.KeccakPortRecord)
    (ramAt : ℕ → Ports.Ram) (data : bundle.Data) (c : Fin keccak.partitions.length)
    (lane r b : ℕ) (hlane : lane < writerWords (cornerPartition keccak c)) :
    (honestSources (bundle := bundle) keccak records ramAt).old data c.val
        (weightOffset (writerWords (cornerPartition keccak c)) (writerIndex (cornerPartition
          keccak c)) lane) r b +
      (honestSources (bundle := bundle) keccak records ramAt).increment data c.val
        (weightOffset (writerWords (cornerPartition keccak c)) (writerIndex (cornerPartition
          keccak c)) lane) r b =
      bitOf (writtenWord (cornerPartition keccak c) (records c r) (ramAt (records c r).cycle)
        lane) b := by
  obtain ⟨hdiv, hmod⟩ :=
    weightOffset_div_mod (port := writerIndex (cornerPartition keccak c)) hlane
  simp only [honestSources, c.isLt, ↓reduceDIte, Fin.eta, honestIncrement, honestOld, hdiv,
    hmod, ↓reduceIte]
  rw [writtenWord, bitOf_xor]

end BinaryJoltQed.Piop.Keccak.Link
