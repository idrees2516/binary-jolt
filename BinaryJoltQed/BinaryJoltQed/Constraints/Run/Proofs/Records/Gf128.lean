import BinaryJoltQed.Constraints.Run.Defs.Records.Gf128
import BinaryJoltQed.Ext.Gf128.Proofs.Multiply
import BinaryJoltQed.Ext.Gf128.Proofs.Step
import BinaryJoltQed.Protocol.Defs.Bytecode

/-!
# Configured whole runs: the Xgf128 record relation is complete and fixes the destination pair

The relation of an Xgf128 record is the membership of its cycle and one field equation. This
file proves the two facts that later packages need.

* Completeness: the honest record of a step satisfies the relation with the honest sources
  (`GfStep.record_holds`, `honestGfRecords_hold`).
* Soundness of the relation: when the sources read the registers that the instruction reads, a
  record that satisfies the relation fixes both words of the destination pair. They are the
  words that `Ext.Gf128.step` writes (`GfRecordHolds.step_low`, `GfRecordHolds.step_high`).

Both follow from one equivalence, `gfProductHolds_iff`. The product equation holds exactly when
the destination pair receives the class's result computed from the source pairs.

## Main statements

* `shiftedWord_eq`: a word times `X^k` is the shifted word, for `k ≤ 64`.
* `ofBitVec_pair`, `ofBitVec_shiftLeft_xor`, `highHalf_xor`: words and pairs in the field.
* `mul_roles_iff`, `macc_roles_iff`, `horner_roles_iff`: each role table as a field identity.
* `gfProductHolds_iff`: the product equation is the class's result.
* `GfStep.record_holds`, `honestGfRecords_hold`: completeness.
* `Full.Gf128Set.adviceCode_injective`, `GfRecordHolds.op_eq`: the advice code at the cycle fixes
  the class of the record.
* `GfSources.ReadsRow.membership_iff_mode`, `GfRecordHolds.op_eq_of_row`: on a lowered row the
  membership clauses are the mode test, and fix the class.
* `Full.Gf128Set.pairCodes_eq`, `Full.Gf128Set.mem_pairCodes_iff`, `Full.Gf128Set.row_pairTest`:
  the packed `Pair` lane tests the advice codes, and every lowered Xgf128 row passes the test.
* `GfRecordHolds.writtenPair_eq`, `GfRecordHolds.step_low`, `GfRecordHolds.step_high`,
  `GfRecordHolds.writePair_eq`: the destination pair.
* `GfStep.productRecord_eq`: Rust's two encoders agree.
-/

namespace BinaryJoltQed.Constraints.Run

open BinaryJoltQed.Rv64i (Reg Word)
open BinaryJoltQed.Ext.Gf128
open BF128Ghash BinaryField

/-! ## Words in the field -/

/-- **A word times `X^k` is the word shifted left by `k` bits,** when `k ≤ 64`. A 64-bit word
has degree below 64, so the product has degree below 128 and needs no reduction. The premise
`k ≤ 64` is what rules out the reduction. -/
theorem shiftedWord_eq (w : Word) {k : ℕ} (hk : k ≤ 64) :
    shiftedWord w k = ofBitVec (w.setWidth 128 <<< k) := by
  have hw : (w.setWidth 128).toNat < 2 ^ 64 := by
    rw [BitVec.toNat_setWidth]
    exact lt_of_le_of_lt (Nat.mod_le _ _) w.isLt
  apply eq_of_toQuot_eq
  rw [shiftedWord, toQuot_mul]
  simp only [toQuot, toBitVec_ofBitVec]
  rw [toPoly_shiftLeft_no_overflow _ hw (by omega), toPoly_one_shiftLeft k (by omega), map_mul]
  ring

/-- The field element of a register pair is its low word plus `X^64` times its high word. -/
theorem ofBitVec_pair (lo hi : Word) :
    ofBitVec (pair lo hi) =
      ofBitVec (lo.setWidth 128 <<< 0) + ofBitVec (hi.setWidth 128 <<< 64) := by
  rw [← ofBitVec_xor]
  congr 1
  ext j hj
  simp only [pair, ← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append, BitVec.getLsbD_xor,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
  grind

/-- A shifted XOR of two words is the sum of the shifted words in the field. -/
theorem ofBitVec_shiftLeft_xor (a b : Word) (k : ℕ) :
    ofBitVec ((a ^^^ b).setWidth 128 <<< k) =
      ofBitVec (a.setWidth 128 <<< k) + ofBitVec (b.setWidth 128 <<< k) := by
  rw [← ofBitVec_xor]
  congr 1
  ext j hj
  simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth]
  grind

/-- The high word of an XOR is the XOR of the high words. -/
theorem highHalf_xor (x y : BitVec 128) : highHalf (x ^^^ y) = highHalf x ^^^ highHalf y := by
  ext j hj
  simp only [highHalf, BitVec.getElem_extractLsb', BitVec.getElem_xor, BitVec.getLsbD_xor]

/-! ## The role tables as field identities

In characteristic two, `x + y = 0` says `x = y`. Each lemma below states this for one class.
Write `A` and `B` for the factors, `o` for the low output word and `i` for the shifted high
increment. `p` is the shifted old high word of `rd`, and `q` its old low word.
-/

/-- The multiply equation `A * B + (o + p) + i = 0` says the new pair `o + (p + i)` is
`A * B`. -/
theorem mul_roles_iff (A B o p i : ConcreteBF128Ghash) :
    A * B + (o + p) + i = 0 ↔ o + (p + i) = A * B := by
  have two : (2 : ConcreteBF128Ghash) = 0 := CharTwo.two_eq_zero
  constructor <;> intro h
  · linear_combination h - A * B * two
  · linear_combination h + A * B * two

/-- The multiply-accumulate equation `A * B + (o + q) + i = 0` says the new pair `o + (p + i)`
is the old pair `q + p` plus `A * B`. -/
theorem macc_roles_iff (A B o p q i : ConcreteBF128Ghash) :
    A * B + (o + q) + i = 0 ↔ o + (p + i) = q + p + A * B := by
  have two : (2 : ConcreteBF128Ghash) = 0 := CharTwo.two_eq_zero
  constructor <;> intro h
  · linear_combination h - (A * B + q) * two
  · linear_combination h + (A * B + q) * two

/-- The Horner equation `D * A + (o + (p + b)) + i = 0` says the new pair `o + (p + i)` is
`D * A + b`. Here `D` is the old pair of `rd`, `A` the pair of `rs1` and `b = b₀ + b₁` the pair of
`rs2`. -/
theorem horner_roles_iff (D A o p b₀ b₁ i : ConcreteBF128Ghash) :
    D * A + (o + (p + (b₀ + b₁))) + i = 0 ↔ o + (p + i) = D * A + (b₀ + b₁) := by
  have two : (2 : ConcreteBF128Ghash) = 0 := CharTwo.two_eq_zero
  constructor <;> intro h
  · linear_combination h - (D * A + (b₀ + b₁)) * two
  · linear_combination h + (D * A + (b₀ + b₁)) * two

/-! ## The product equation -/

/-- **The product equation holds exactly when the destination pair receives the result.** The
result is the class's operation on the pairs `rs1`, `rs2` and `rd` that the sources hold before
the cycle. The destination pair after the cycle is `GfSources.writtenPair`. This is the meaning
of the role table `gfRoles`. -/
theorem gfProductHolds_iff (s : GfSources) (r : GfRecord) :
    GfProductHolds s r ↔
      s.writtenPair r =
        r.op.eval (ofBitVec (pair s.rs1 s.rs1Hi)) (ofBitVec (pair s.rs2 s.rs2Hi))
          (ofBitVec (pair s.rdPre s.rdPreHi)) := by
  obtain ⟨cycle, op, inc⟩ := r
  have h0 : ∀ w : Word, shiftedWord w 0 = ofBitVec (w.setWidth 128 <<< 0) :=
    fun w => shiftedWord_eq w (Nat.zero_le _)
  have h64 : ∀ w : Word, shiftedWord w 64 = ofBitVec (w.setWidth 128 <<< 64) :=
    fun w => shiftedWord_eq w le_rfl
  cases op <;>
    simp only [GfProductHolds, gfRoles, GfSources.roleValue, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, GfSources.read, GfRecord.highValue,
      GfSources.writtenPair, Op.eval, h0, h64, ofBitVec_pair, ofBitVec_shiftLeft_xor]
  · exact mul_roles_iff _ _ _ _ _
  · exact macc_roles_iff _ _ _ _ _ _
  · exact horner_roles_iff _ _ _ _ _ _ _

/-! ## Completeness -/

/-- The honest sources of a step read the registers that its instruction reads. -/
theorem GfStep.sources_readsRegisters (st : GfStep) :
    st.sources.ReadsRegisters st.instr st.regs := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The honest record of a step satisfies the relation** with the honest sources of the
step. -/
theorem GfStep.record_holds (st : GfStep) : GfRecordHolds st.sources st.record := by
  refine ⟨rfl, rfl, (gfProductHolds_iff _ _).2 ?_⟩
  have h := readPair_step st.instr st.regs
  simp only [readPair] at h
  simp only [GfSources.writtenPair, GfStep.sources, GfStep.record, ← BitVec.xor_assoc,
    BitVec.xor_self, BitVec.zero_xor]
  exact h

/-- **Honest records satisfy the relation.** The premise says each step lies in the trace of
length `T`, and the trace holds the honest sources of the step at the step's cycle. -/
theorem honestGfRecords_hold {T : ℕ} (steps : List GfStep) (sourcesAt : Fin T → GfSources)
    (h : ∀ st ∈ steps, ∃ inTrace : st.cycle < T, sourcesAt ⟨st.cycle, inTrace⟩ = st.sources) :
    GfRecordsHold sourcesAt (honestGfRecords steps) := by
  intro r hr
  obtain ⟨st, hst, rfl⟩ := List.mem_map.1 hr
  obtain ⟨inTrace, hs⟩ := h st hst
  refine ⟨inTrace, ?_⟩
  change GfRecordHolds (sourcesAt ⟨st.cycle, inTrace⟩) st.record
  rw [hs]
  exact st.record_holds

/-! ## The relation fixes the destination pair -/

/-- Distinct operations have distinct advice codes. -/
theorem _root_.BinaryJoltQed.Full.Gf128Set.adviceCode_injective :
    Function.Injective Full.Gf128Set.adviceCode := by
  intro a b h
  cases a <;> cases b <;> first | rfl | (exfalso; revert h; decide)

/-- Distinct operations have distinct flavours. -/
theorem _root_.BinaryJoltQed.Full.Gf128Set.flavour_injective :
    Function.Injective Full.Gf128Set.flavour := by
  intro a b h
  cases a <;> cases b <;> first | rfl | (exfalso; revert h; decide)

/-- **The bytecode row fixes the class of the record.** If the immediate at the record's cycle
is the advice code of instruction `i`'s operation, the record has that operation. The premise
comes from the bytecode row of the cycle. -/
theorem GfRecordHolds.op_eq {s : GfSources} {r : GfRecord} (h : GfRecordHolds s r) {i : Instr}
    (himm : s.imm = Full.Gf128Set.adviceCode i.op) : r.op = i.op := by
  exact Full.Gf128Set.adviceCode_injective (h.code.symm.trans himm)

/-- **On a lowered Xgf128 row, the membership clauses are the mode test.** The two clauses say
the `ADVICE` selector is set and the immediate is the advice code of `op`. On the row of an
Xgf128 instruction, they hold exactly when the row's mode names the flavour of `op`.

The premise `hs` says the selector and immediate sources hold the fields of that row. -/
theorem GfSources.ReadsRow.membership_iff_mode {s : GfSources} {pc : Word} {i : Instr}
    (hs : s.ReadsRow (Full.Gf128Set.row pc i)) (op : Op) :
    (s.advice = true ∧ s.imm = Full.Gf128Set.adviceCode op) ↔
      (Full.Gf128Set.row pc i).mode = some (.gf (Full.Gf128Set.flavour op)) := by
  have key : Full.Gf128Set.adviceCode i.op = Full.Gf128Set.adviceCode op ↔
      Full.Gf128Set.flavour i.op = Full.Gf128Set.flavour op :=
    ⟨fun e => by rw [Full.Gf128Set.adviceCode_injective e],
      fun e => by rw [Full.Gf128Set.flavour_injective e]⟩
  rw [hs.advice, hs.imm]
  simpa [Full.Gf128Set.row] using key

/-- **A record holding on a lowered Xgf128 row has the instruction's operation.** The premise
`hs` says the membership sources hold the fields of the row of instruction `i`. -/
theorem GfRecordHolds.op_eq_of_row {s : GfSources} {r : GfRecord} (h : GfRecordHolds s r)
    {pc : Word} {i : Instr} (hs : s.ReadsRow (Full.Gf128Set.row pc i)) : r.op = i.op := by
  exact h.op_eq hs.imm

/-! ## The packed `Pair` test -/

/-- **The `Pair` immediates are the advice codes.** The packed sheet sets the `Pair` lane on a
valid `ADVICE` row whose immediate lies in `Protocol.Configured.pairCodes`. That list is the advice
code of each Xgf128 operation, in flavour order.
`crates/binary-jolt-arith/src/bytecode/mode.rs::Mode::code` -/
theorem _root_.BinaryJoltQed.Full.Gf128Set.pairCodes_eq :
    Protocol.Configured.pairCodes = [Op.mul, Op.macc, Op.horner].map Full.Gf128Set.adviceCode :=
  rfl

/-- **A word is a `Pair` immediate exactly when it is the advice code of an Xgf128 operation.** -/
theorem _root_.BinaryJoltQed.Full.Gf128Set.mem_pairCodes_iff (c : Word) :
    c ∈ Protocol.Configured.pairCodes ↔ ∃ op, Full.Gf128Set.adviceCode op = c := by
  rw [Full.Gf128Set.pairCodes_eq, List.mem_map]
  constructor
  · rintro ⟨op, -, h⟩
    exact ⟨op, h⟩
  · rintro ⟨op, h⟩
    exact ⟨op, by cases op <;> simp, h⟩

/-- **Every lowered Xgf128 row passes the packed `Pair` test.** The row selects `ADVICE`, and its
immediate is one of `Protocol.Configured.pairCodes`. With `xgf128` and a valid row, this is
`Full.pairAt`, so the sheet sets the row's `Pair` lane. Rust's `pair` test reads the row's mode
`Mode::Gf` instead, which the same row carries.
`crates/binary-jolt-arith/src/codec.rs::Codec::encode` -/
theorem _root_.BinaryJoltQed.Full.Gf128Set.row_pairTest (pc : Word) (i : Instr) :
    (Full.Gf128Set.row pc i).variant = some .ADVICE ∧
      (Full.Gf128Set.row pc i).imm ∈ Protocol.Configured.pairCodes :=
  ⟨rfl, (Full.Gf128Set.mem_pairCodes_iff _).2 ⟨i.op, rfl⟩⟩

/-- **A record satisfying the relation fixes the destination pair to the instruction's
result.** The premises say the sources hold the registers that `i` reads, and the record has
`i`'s operation. -/
theorem GfRecordHolds.writtenPair_eq {s : GfSources} {r : GfRecord} (h : GfRecordHolds s r)
    {i : Instr} {regs : Reg → Word} (hs : s.ReadsRegisters i regs) (hop : r.op = i.op) :
    s.writtenPair r = i.result regs := by
  rw [(gfProductHolds_iff s r).1 h.product, hop, hs.rs1, hs.rs1Hi, hs.rs2, hs.rs2Hi, hs.rdPre,
    hs.rdPreHi]
  rfl

/-- **The low word of the destination pair** after the cycle is the one `Ext.Gf128.step` writes.
The premises are those of `GfRecordHolds.writtenPair_eq`. -/
theorem GfRecordHolds.step_low {s : GfSources} {r : GfRecord} (h : GfRecordHolds s r)
    {i : Instr} {regs : Reg → Word} (hs : s.ReadsRegisters i regs) (hop : r.op = i.op) :
    s.rdOut = step i regs i.rd.low := by
  have hw := congrArg (fun x => lowHalf x.toBitVec) (h.writtenPair_eq hs hop)
  rw [Ext.Gf128.step_low]
  simpa [GfSources.writtenPair] using hw

/-- **The high word of the destination pair** after the cycle is the one `Ext.Gf128.step`
writes. It is the old high word XOR the record's high increment. The premises are those of
`GfRecordHolds.writtenPair_eq`. -/
theorem GfRecordHolds.step_high {s : GfSources} {r : GfRecord} (h : GfRecordHolds s r)
    {i : Instr} {regs : Reg → Word} (hs : s.ReadsRegisters i regs) (hop : r.op = i.op) :
    s.rdPreHi ^^^ r.highIncrement = step i regs i.rd.high := by
  have hw := congrArg (fun x => highHalf x.toBitVec) (h.writtenPair_eq hs hop)
  rw [Ext.Gf128.step_high]
  simpa [GfSources.writtenPair] using hw

/-- **The registers after the cycle are those of `Ext.Gf128.step`** when the destination pair
receives the words the relation fixes. The premises are those of
`GfRecordHolds.writtenPair_eq`. -/
theorem GfRecordHolds.writePair_eq {s : GfSources} {r : GfRecord} (h : GfRecordHolds s r)
    {i : Instr} {regs : Reg → Word} (hs : s.ReadsRegisters i regs) (hop : r.op = i.op) :
    writePair regs i.rd (s.writtenPair r) = step i regs := by
  rw [h.writtenPair_eq hs hop]
  rfl

/-! ## Rust's two encoders -/

/-- **Rust's two encoders give the same record.** `GfStep.productRecord` computes the high
increment from the product. `GfStep.record` reads it from the registers before and after the
step. -/
theorem GfStep.productRecord_eq (st : GfStep) : st.productRecord = st.record := by
  obtain ⟨cycle, i, regs⟩ := st
  simp only [GfStep.productRecord, GfStep.record, GfRecord.mk.injEq, true_and, step_high]
  cases hop : i.op <;>
    simp only [Instr.result, hop, Op.eval, toBitVec_add, highHalf_xor, readPair,
      toBitVec_ofBitVec, highHalf_pair] <;>
    first
    | ac_rfl
    | (ext j hj; simp only [BitVec.getElem_xor]; grind)

end BinaryJoltQed.Constraints.Run
