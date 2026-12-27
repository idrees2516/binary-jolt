import BinaryJoltQed.Piop.Binary.Proofs.CommittedCells
import BinaryJoltQed.Piop.Binary.Proofs.HighIncrement
import BinaryJoltQed.Piop.Binary.Proofs.Pointer
import BinaryJoltQed.Protocol.Tables.Succinct

/-!
# The certified high increment holds bits

With an Xgf128 family, Rust's high increment is the table that the Xgf128 record reduction
certifies (`BinaryView.HighCertified`). This file reads that table at Boolean points.

## What Rust claims about the high increment

* `memory.value` opens `IncHi` at $(r_{\mathrm{bit}}, r_5)$. It hands the value to the record
  reduction unchanged [1, 2].
* The reduction's input is $\beta C + \omega I + \sum_s \mu_s P_s$, with $I$ that opening [3].
  Its write term is $\omega \sum_i \prod_u D'_u(i)\, W_i(r_{\mathrm{bit}})$, with the pointer
  factor at $r_5$ [4, 5]. The write term has no live mask: every record slot counts.
* No check makes the records name distinct cycles. The coverage check is a parity argument:
  $\sum_{i < \mathit{live}} \mathrm{eq}(r_3, p_i)$ matches $\mathrm{Advice}(r_3)$ in
  characteristic two [6, 7]. It is not needed here: a sum of bits is a bit in characteristic two.
* No check reads the committed high words as bits. They are cells of the committed bit table,
  which the commitment scheme authenticates as bits [8].

[1] `stages/memory/value/val_evaluation.rs::RegistersValEvaluation::derive_opening_points`,
`:162`
[2] `crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`
[3] `crates/binary-jolt-verifier/src/bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare`
[4] `crates/binary-jolt-verifier/src/stages/link/binary/gf.rs::reads`
[5] `crates/binary-jolt-verifier/src/stages/link/binary/gf.rs::RecordReduction::new`
[6] `crates/binary-jolt-verifier/src/bitz/bridge/records.rs:6` (module documentation)
[7] `crates/binary-jolt-verifier/src/stages/router/cycles/ports/coverage.rs::check_port_advice_coverage`
[8] `crates/binary-jolt-verifier/src/commitment.rs::BitsCommitmentScheme`

## Main statements

* `DigitPointer.digitProduct_bits`: at a Boolean cycle point the pointer factor of a record is
  the indicator of the record's cycle.
* `BinaryView.highBoolean_of_certified`: a certified high increment holds bits, given encoded
  digits and committed high words that are bits.
* `BinaryView.committedWords_isBit`: words read from the committed bit table are bits.
* `TraceSources.highBoolean_of_highAsRust`: with a GF family, Rust's high increment holds bits.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Interactive Verifier.Transcript
open Integer (cubeWeight)
open Composition.Full (committedBundle)
open Spec.Full.Epoch1 (Shape)
open Protocol.Tables (IsBit)

/-- **The equality weight at a Boolean point is the indicator of its index**:
$\mathrm{eq}(\mathrm{bits}(a), c) = [a = c]$ for $c < 2^n$.

How to read it: `Protocol.bits a` is the Boolean point of index `a`, low bit first. -/
theorem cubeWeight_bits {n : ℕ} (a : Fin (2 ^ n)) {c : ℕ} (hc : c < 2 ^ n) :
    cubeWeight (Protocol.bits a : Fin n → F128) c = if a.val = c then 1 else 0 := by
  unfold cubeWeight
  split
  · rename_i h
    subst h
    refine Finset.prod_eq_one fun k _ => ?_
    cases bit : a.val.testBit k <;> simp [Protocol.bits, bit]
  · rename_i ne
    have different : ∃ k : Fin n, a.val.testBit k ≠ c.testBit k := by
      by_contra! same
      refine ne (Nat.eq_of_testBit_eq fun i => ?_)
      by_cases hi : i < n
      · exact same ⟨i, hi⟩
      · have le := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hi)
        rw [Nat.testBit_lt_two_pow (a.isLt.trans_le le), Nat.testBit_lt_two_pow (hc.trans_le le)]
    obtain ⟨k, hk⟩ := different
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    cases ha : a.val.testBit k <;> cases hb : c.testBit k <;> simp [Protocol.bits, ha, hb] at hk ⊢

namespace DigitPointer

variable {O : OracleBundle} {logT : ℕ} (pointer : DigitPointer O logT)

/-- **The pointer factor at a Boolean cycle point is the indicator of the record's cycle.**
When the digits name the cycles `cycle`, the pointer factor of a record at the Boolean point of
cycle $j$ is one if the record names $j$ and zero otherwise.

Why each premise is there: `hEncodes` says the digits are one-hot and name `cycle`. `hRecord`
keeps the record inside the table, where `hEncodes` speaks.
`crates/binary-jolt-verifier/src/stages/link/binary/gf.rs::reads` -/
theorem digitProduct_bits {data : O.Data} {logRecords : ℕ} {cycle : ℕ → ℕ}
    (hEncodes : pointer.Encodes data logRecords cycle) (j : Fin (2 ^ logT)) {record : ℕ}
    (hRecord : record < 2 ^ logRecords) :
    pointer.digitProduct data (Protocol.bits j) record = if j.val = cycle record then 1 else 0 := by
  rw [pointer.digitProduct_of_encodes data logRecords cycle hEncodes _ record hRecord]
  exact cubeWeight_bits j (hEncodes record hRecord).1

end DigitPointer

/-- **A sum of bits is a bit in characteristic two.** If every term is 0 or 1, so is the sum,
since $1 + 1 = 0$ in a binary field.

How to read it: `IsBit x` says `x = 0 ∨ x = 1`. A record stage that reads a scattered table
sums the committed bits of the records at one cycle; this lemma keeps that sum a bit. -/
theorem isBit_sum {ι : Type} (s : Finset ι) (f : ι → F128)
    (h : ∀ x ∈ s, IsBit (f x)) : IsBit (∑ x ∈ s, f x) := by
  refine Finset.sum_induction f IsBit (fun a b ha hb => ?_) (Or.inl rfl) h
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact Or.inl (add_zero 0)
  · exact Or.inr (zero_add 1)
  · exact Or.inr (add_zero 1)
  · exact Or.inl (CharTwo.add_self_eq_zero 1)

/-- **The extension of a high increment at Boolean points is the table entry.** -/
theorem highExtension_bits {logT : ℕ} (high : Fin 64 → Fin (2 ^ logT) → F128) (i : Fin 64)
    (j : Fin (2 ^ logT)) :
    highExtension high (Protocol.bits (n := Integer.Bridge.wordBits) i) (Protocol.bits j) =
      high i j := by
  simp [highExtension, Protocol.EvalContext.mleAt, Protocol.eq_bits]

/-- **A weight read at a Boolean bit point is the weight of that bit.** -/
theorem bitWeight_bits (weight : VirtualOperands.Weight F128) (i : Fin 64) (record : ℕ) :
    RecordReduction.bitWeight weight (Protocol.bits (n := Integer.Bridge.wordBits) i) record =
      weight record i := by
  unfold RecordReduction.bitWeight
  have hw (b : Fin 64) :
      cubeWeight (Protocol.bits (n := Integer.Bridge.wordBits) i : Fin _ → F128)
      b.val = if i.val = b.val then 1 else 0 :=
    cubeWeight_bits (n := Integer.Bridge.wordBits) i b.isLt
  refine (Fintype.sum_eq_single i fun b hb => ?_).trans ?_
  · rw [hw b, ite_eq_right fun h => hb (Fin.ext h).symm, zero_mul]
  · rw [hw i, ite_eq_left rfl, one_mul]

namespace BinaryView

variable {O : OracleBundle} (view : BinaryView O) (digits : DigitPointer O view.logT)

/-- **A certified high increment holds bits.** If the record stage certifies the table `high`
at every point, every entry of `high` is 0 or 1.

How to read it: at the Boolean point of bit $b$ and cycle $j$, the certificate says
$H(b, j) = \sum_{i : p_i = j} W_i(b)$. Each summand is a bit, and in characteristic two a sum of
bits is a bit. So two records at one cycle do no harm.

Why each premise is there: `hCert` is the record stage's claim (`HighAsRust` with a GF family).
`hEncodes` says the digits are one-hot and name `cycle`; the component's relation gives it with
`cycle` the view's pointers. `hWords` says the committed high words hold bits, on every record
slot, since the write term has no live mask.
`crates/binary-jolt-verifier/src/stages/link/binary/gf.rs::RecordReduction::new` -/
theorem highBoolean_of_certified {data : O.Data} {high : Fin 64 → Fin (2 ^ view.logT) → F128}
    {cycle : ℕ → ℕ} (hCert : ∀ p r, view.HighCertified digits data high p r)
    (hEncodes : digits.Encodes data view.logRecords cycle)
    (hWords : ∀ record < 2 ^ view.logRecords, ∀ bit : Fin 64,
      IsBit (view.committed data record bit))
    (i : Fin 64) (j : Fin (2 ^ view.logT)) : IsBit (high i j) := by
  have h := hCert (Protocol.bits i) (Protocol.bits j)
  rw [HighCertified, highExtension_bits] at h
  rw [h]
  refine isBit_sum _ _ fun record _ => ?_
  rw [digits.digitProduct_bits hEncodes j record.isLt, bitWeight_bits]
  split
  · rw [one_mul]
    exact hWords record record.isLt i
  · rw [zero_mul]
    exact Or.inl rfl

/-- **Words read from the committed bit table are bits.** Take a view over the committed bundle
whose every word bit is zero or a committed cell. Then every word bit is 0 or 1.

Why the premise is there: `hCells` says where the view reads its words. A slot outside the
family's placement reads zero.
`crates/binary-jolt-verifier/src/commitment.rs::BitsCommitmentScheme` -/
theorem committedWords_isBit (s : Shape) (view : BinaryView (committedBundle s))
    (data : (committedBundle s).Data)
    (hCells : ∀ record bit, view.committed data record bit = 0 ∨
      ∃ cycle column, view.committed data record bit = committedCell s data cycle column)
    (record bit : ℕ) : IsBit (view.committed data record bit) := by
  rcases hCells record bit with h | ⟨cycle, column, h⟩
  · exact Or.inl h
  · rw [h]
    exact committedCell_isBit s data cycle column

end BinaryView

namespace TraceSources

variable {admitted : Verifier.Admitted} {O : OracleBundle} (sources : TraceSources admitted O)

/-- **With a GF family, Rust's high increment holds bits.**

Why each premise is there: `hRust` is `HighAsRust` with a GF family: the Xgf128 record stage
certifies the high increment. `hEncodes` and `hWords` are as in
`BinaryView.highBoolean_of_certified`. No premise asks for one record per cycle: Rust checks
only the parity of the records at each cycle, and the proof does not need more. -/
theorem highBoolean_of_highAsRust {view : BinaryView O} {digits : DigitPointer O view.logT}
    {hLogT : view.logT = admitted.logT} (hRust : sources.HighAsRust true view digits hLogT)
    (data : O.Data) {cycle : ℕ → ℕ} (hEncodes : digits.Encodes data view.logRecords cycle)
    (hWords : ∀ record < 2 ^ view.logRecords, ∀ bit : Fin 64,
      IsBit (view.committed data record bit)) :
    sources.HighBoolean data := fun i j => by
  have h := view.highBoolean_of_certified digits (hRust data) hEncodes hWords i
    (Fin.cast (by rw [hLogT]) j)
  simpa using h

end TraceSources

end BinaryJoltQed.Piop.Binary
