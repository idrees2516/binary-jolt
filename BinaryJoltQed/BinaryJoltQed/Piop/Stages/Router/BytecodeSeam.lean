import BinaryJoltQed.Exec.FetchedOpenings
import BinaryJoltQed.Piop.Stages.Router.Slots.DeferredDefs
import BinaryJoltQed.Piop.Stages.Router.ToTail
import BinaryJoltQed.Protocol.SheetReading

/-!
# The terms of `memory.bytecode` that no stage of the tail leaves

`memory.bytecode` checks one claim for each of its terms (`BytecodeInputHolds`). The read and
value terms are claims of `memory.read` and `memory.value` (`Piop/Stages/TailClaims.lean`). This
file reads each remaining term, at the input `bytecodeInputOf x y z` that the tail builds from its
input `x` and any outputs `y`, `z` of `memory.read` and `memory.value`, as a fact about an
earlier stage, about the witness or about the public program:

* the nine fetched claims of `router.cycles` at `r₃` (`Imm`, `FallThroughPC`, `PCPlusImm`, `PC`,
  `Variant`, `ShiftKind`, `AccessKind`, `KeyKind`, `Branch`): the term holds iff the claimed value
  in `x.fetched` is the true value of the same name at `(x, r₃)` (`routerOpenings`), which
  `router.cycles` sends. The true value of the term, `∑_k ρ_t(k) ∑_j eq(r₃, j) BcRa[k, j]`, is
  that opening with the two sums swapped;
* the next term: it holds iff the `NextPC` claim is the true `NextPC(p, r₃)`. The true value of
  the term is `∑_j next(r₃, j) PC(p, j)`; on Boolean cycles `next(r₃, j)` weights `j = i + 1`
  by `eq(r₃, i)`, so this is `NextPC(p, r₃)` without the last cycle, whose successor is the final
  PC, with weight `eq(r₃, T − 1) = ∏_i r₃ᵢ` (paper, `eq:piop-next`). The final-PC term of the
  claimed value cancels that difference for every witness;
* the entry term: it holds iff the PC fetched at cycle zero, read at `p = x_{0:6}`, is the entry
  PC read at `p` (`EntryAt`, in `Router/Slots/DeferredDefs.lean`). It is a condition on the
  witness. `router.slots` binds it at its slot point `x` from the claim `EntryPc`
  (`routerSlotsDeferredStage`), and `router.cycles` passes it on
  (`routerCyclesDeferredStage_post`);
* the membership term: it holds iff the final row of the public program is a valid row
  (`FinalRowValid`). It depends on the public program and on the final PC of the admitted proof
  header (`Admitted.pubAt`), not on the committed data. Admission checks that the final PC indexes
  a row, so the final row exists, but not that this row is valid: the term does not hold for
  every admitted statement.

## Main definitions

* `FinalRowValid`: the final row of the public program is valid.
* `FetchedAgree`: the fetched claims of `router.cycles` are its openings.

## Main statements

* `termTrueValue_router`, `termTrueValue_next`, `termTrueValue_entry`, `termTrueValue_kappa`:
  the true values of the terms.
* `bytecodeTerm_router_iff`: a fetched term of `router.cycles` holds iff its claim is the opening.
* `bytecodeTerm_next_iff`: the next term holds iff the `NextPC` claim is the opening.
* `bytecodeTerm_entry_iff`: the entry term holds iff `EntryAt`.
* `bytecodeTerm_kappa_iff`: the membership term holds iff `FinalRowValid`.
* `bytecodeTerms_iff`: all these terms hold iff `FetchedAgree`, `EntryAt` and `FinalRowValid`.

## References

* `crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::upstream_cells`
  (lines 192-202) takes the fetched claims and `NextPC` from the output of `router.cycles`.
* `BytecodeReadAddress::new`, at
  `crates/binary-jolt-verifier/src/stages/memory/bytecode/bytecode_read.rs:49-74`, forms
  the entry claim `lift(entry, p)` (line 66) and the final-PC term `(∏_i r₃ᵢ) lift(final, p)`
  (lines 68-86), after `check_final_pc` (line 62).
* `BytecodeReadAddress::expected_in`, at
  `crates/binary-jolt-verifier/src/stages/memory/bytecode/bytecode_read.rs:308-340`, adds
  the membership term `κ eq(f, a_bc) ∑_y col_y(a_bc)`, whose claim is one.
* `sections/04_piop.tex`, equation `eq:piop-next`: the weight of the last cycle is `∏_i r₃ᵢ`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt slice)
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Verifier.Transcript (F128)
open BinaryJoltQed.Verifier.Stages.Memory.Bytecode (Claims)
open BinaryJoltQed.Verifier.Stages.Router.Cycles (Values)

variable {admitted : Admitted} {O : OracleBundle} {view : TableView admitted O}
  {shape : CycleBatchShape admitted}

/-! ## The entry and membership conditions -/

variable (admitted) in
/-- **The final row of the public program is valid**: the final PC indexes a row `f`, and `f`
selects one variant. Admission checks only that `f` exists (`check_final_pc`); the membership
claim of `memory.bytecode` checks that it is valid.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/bytecode_read.rs:308-340`
(`BytecodeReadAddress::expected_in`) -/
def FinalRowValid : Prop :=
  ∃ f, admitted.pub.finalRow = some f ∧ admitted.pub.valid f = true

/-! ## Weighted sums over the cycles -/

/-- Swapping the row and cycle sums of a term with any cycle weight `E`. -/
private theorem sum_mle_mul_fetch {m N : ℕ} {ι : Type} [Fintype ι] (a : Fin m → F128)
    (E : Fin N → F128) (g : ι → Fin (2 ^ m) → F128) (B : ι → Fin N → F128) :
    ∑ k, mleAt a (g k) * ∑ j, E j * B k j =
      ∑ j, E j * mleAt a fun u => ∑ k, B k j * g k u := by
  simp only [mleAt, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The successor weight shifts a cycle table one place, with zero after the last cycle. -/
private theorem sum_next_mul {n : ℕ} (r : Fin n → F128) (f : Fin (2 ^ n) → F128) :
    ∑ l, Protocol.next r (bits l) * f l =
      mleAt r (fun j => ∑ l, (if l.val = j.val + 1 then 1 else 0) * f l) := by
  simp only [mleAt, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm (f := fun j l => Protocol.eq r (bits j) *
    (if l.val = j.val + 1 then 1 else 0) * f l)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_mul]
  erw [Exec.next_testBit n l.val l.isLt]
  by_cases h : l.val = 0
  · simp [h]
  let prev : Fin (2 ^ n) := ⟨l.val - 1, by omega⟩
  have hPrev (j : Fin (2 ^ n)) : l.val = j.val + 1 ↔ j = prev := by
    simp only [Fin.ext_iff, prev]
    omega
  simp only [hPrev, h, ↓reduceIte, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ]
  rfl

/-- The weight `eq(r, T − 1)` of the last cycle is `∏_i rᵢ`. -/
private theorem mleAt_last {n : ℕ} (r : Fin n → F128) (a : F128) :
    mleAt r (fun j => if j.val + 1 = 2 ^ n then a else 0) = (∏ i, r i) * a := by
  let last : Fin (2 ^ n) := ⟨2 ^ n - 1, by have := Nat.two_pow_pos n; omega⟩
  have hLast (j : Fin (2 ^ n)) : j.val + 1 = 2 ^ n ↔ j = last := by
    simp only [Fin.ext_iff, last]
    omega
  have hWeight : Protocol.eq r (bits last) = ∏ i, r i := by
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [bits, last, Nat.testBit_two_pow_sub_one, i.isLt, decide_true, ↓reduceIte]
    rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
  simp only [mleAt, hLast, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    hWeight]

/-- At the zero point the extension reads cycle zero. -/
private theorem mleAt_zero {n : ℕ} (f : Fin (2 ^ n) → F128) :
    mleAt (fun _ => 0) f = f ⟨0, Nat.two_pow_pos n⟩ := by
  have hZero : (fun _ => 0 : Fin n → F128) = bits (⟨0, Nat.two_pow_pos n⟩ : Fin (2 ^ n)) := by
    funext i
    simp [bits]
  simp only [mleAt, hZero, eq_bits, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

/-! ## The true values of the terms -/

/-- **The true value of each fetched term of `router.cycles` is the opening of the same name** at
`(x, r₃)`, which `router.cycles` sends (`routerOpenings`): the sums over rows and cycles swap. -/
theorem termTrueValue_router (x : BytecodeInput admitted) (bits : BitTable admitted) :
    let v := routerOpenings bits x.x x.r₃
    termTrueValue x bits .imm = v.imm ∧ termTrueValue x bits .fallThroughPC = v.fallThroughPC ∧
      termTrueValue x bits .pcPlusImm = v.pcPlusImm ∧ termTrueValue x bits .pc = v.pc ∧
      termTrueValue x bits .variant = v.variant ∧ termTrueValue x bits .shiftKind = v.shiftKind ∧
      termTrueValue x bits .accessKind = v.accessKind ∧
      termTrueValue x bits .keyKind = v.keyKind ∧ termTrueValue x bits .branch = v.branch :=
  let B := fun k j => Tables.bcRa admitted.widths (fieldTable bits) k j
  let p := slice x.x 0 6
  ⟨sum_mle_mul_weighted p x.r₃ (fun k i => Tables.wordBit (admitted.pub.imm k) i) B,
    sum_mle_mul_weighted p x.r₃ (fun k i => Tables.wordBit (admitted.pub.ft k) i) B,
    sum_mle_mul_weighted p x.r₃ (fun k i => Tables.wordBit (admitted.pub.pcImm k) i) B,
    sum_mle_mul_weighted p x.r₃ (fun k i => Tables.wordBit (admitted.pub.pc k) i) B,
    sum_mle_mul_weighted (slice x.x 10 6) x.r₃
      (fun k q => Tables.ofBool (admitted.pub.variant k q)) B,
    sum_mle_mul_weighted (slice x.x 12 3) x.r₃
      (fun k q => Tables.ofBool (admitted.pub.shiftKind k q)) B,
    sum_mle_mul_weighted (slice x.x 11 4) x.r₃
      (fun k q => Tables.ofBool (admitted.pub.accessKind k q)) B,
    sum_mle_mul_weighted (slice x.x 14 3) x.r₃
      (fun k q => Tables.ofBool (admitted.pub.keyKind k q)) B,
    sum_mul_weighted x.r₃ (fun k => Tables.ofBool (admitted.pub.branch k)) B⟩

/-- **The true next term is `NextPC(p, r₃)` plus the final-PC term** `(∏_i r₃ᵢ) lift(final, p)`,
for every witness: `∑_j next(r₃, j) PC(p, j)` misses the last cycle of `NextPC`, whose value is
the final PC and whose weight is `∏_i r₃ᵢ`; in characteristic two adding the term removes it. -/
theorem termTrueValue_next (x : BytecodeInput admitted) (bits : BitTable admitted) :
    termTrueValue x bits .next = (routerOpenings bits x.x x.r₃).nextPC +
      (∏ i, x.r₃ i) * lift admitted.pub.final (slice x.x 0 6) := by
  let p := slice x.x 0 6
  let pc := Tables.pc admitted.widths (fieldTable bits) admitted.pub
  have hStep (j : Fin (2 ^ admitted.logT)) :
      (∑ l : Fin (2 ^ admitted.logT), (if l.val = j.val + 1 then (1 : F128) else 0) *
        mleAt p (fun i => pc i l)) =
      mleAt p (fun i => Tables.nextPC admitted.widths (fieldTable bits) admitted.pub i j) +
        if j.val + 1 = 2 ^ admitted.logT then lift admitted.pub.final p else 0 := by
    by_cases h : j.val + 1 < 2 ^ admitted.logT
    · rw [Finset.sum_eq_single ⟨j.val + 1, h⟩ (fun l _ hl => by
          rw [ite_eq_right fun e => hl (Fin.ext e), zero_mul])
        (fun h' => absurd (Finset.mem_univ _) h'),
        ite_eq_left rfl, one_mul, ite_eq_right (Nat.ne_of_lt h), add_zero]
      simp only [Tables.nextPC, dite_eq_left h, pc]
    · rw [Finset.sum_eq_zero (fun l _ => by
          rw [ite_eq_right (by have := l.isLt; omega), zero_mul]),
        ite_eq_left (by have := j.isLt; omega)]
      simp only [Tables.nextPC, dite_eq_right h]
      exact (CharTwo.add_self_eq_zero _).symm
  calc termTrueValue x bits .next
      = ∑ j, Protocol.next x.r₃ (Protocol.bits j) * mleAt p (fun i => pc i j) :=
        sum_mle_mul_fetch p (fun j => Protocol.next x.r₃ (Protocol.bits j))
          (fun k i => Tables.wordBit (admitted.pub.pc k) i)
          (fun k j => Tables.bcRa admitted.widths (fieldTable bits) k j)
    _ = mleAt x.r₃ (fun j =>
          mleAt p (fun i => Tables.nextPC admitted.widths (fieldTable bits) admitted.pub i j) +
            if j.val + 1 = 2 ^ admitted.logT then lift admitted.pub.final p else 0) := by
        rw [sum_next_mul]
        simp only [hStep]
    _ = _ := by
        have hNext : (routerOpenings bits x.x x.r₃).nextPC = mleAt x.r₃ fun j =>
            mleAt p fun i => Tables.nextPC admitted.widths (fieldTable bits) admitted.pub i j :=
          (mleAt_mleAt_eq_twoPartValue _ _ _).symm
        rw [← mleAt_last, hNext]
        exact (Finset.sum_congr rfl fun _ _ => mul_add _ _ _).trans Finset.sum_add_distrib

/-- **The true entry term is `PC(p, 0)`**, the PC fetched at cycle zero read at `p`. -/
theorem termTrueValue_entry (x : BytecodeInput admitted) (bits : BitTable admitted) :
    termTrueValue x bits .entry = mleAt (slice x.x 0 6) fun i =>
      Tables.pc admitted.widths (fieldTable bits) admitted.pub i ⟨0, Nat.two_pow_pos _⟩ :=
  (sum_mle_mul_weighted (slice x.x 0 6) (fun _ => 0)
    (fun k i => Tables.wordBit (admitted.pub.pc k) i)
    (fun k j => Tables.bcRa admitted.widths (fieldTable bits) k j)).trans
    ((mleAt_mleAt_eq_twoPartValue _ _ _).symm.trans (mleAt_zero _))

/-- **The lane sum of a row is its validity**: the variant lanes of a packed row sum to one at a
valid row and to zero at an invalid one, since the admitted rows are encoded. -/
private theorem laneSum_eq_ofBool (k : Fin (2 ^ admitted.logKBytecode)) :
    laneSum (admitted := admitted) k = Tables.ofBool (admitted.pub.valid k) := by
  refine Eq.trans ?_ (sheetReading_valid (R := F128) _ _ admitted.encoded k)
  unfold laneSum SheetReading.valid SheetReading.Configured.valid
  rw [variantCount_rv64i]
  exact Finset.sum_congr rfl fun y _ =>
    (sheetRow_lane _ _ k y.val (Fin.castLE (by decide : Batches.variantLanes ≤ 256) y).isLt).symm

/-- **The true membership term is the validity of the final row**, and zero when the final PC has
no row. -/
theorem termTrueValue_kappa (x : BytecodeInput admitted) (bits : BitTable admitted) :
    termTrueValue x bits .kappa =
      match admitted.pub.finalRow with
      | some f => Tables.ofBool (admitted.pub.valid f)
      | none => 0 := by
  unfold termTrueValue termTable termRow eqFinalAt
  dsimp only [BytecodeTerm.group]
  cases admitted.pub.finalRow with
  | none => simp only [zero_mul, Finset.sum_const_zero]
  | some f =>
    dsimp only
    rw [Finset.sum_eq_single f
        (fun k _ hk => by rw [eq_bits, ite_eq_right (Ne.symm hk), zero_mul])
      (fun h => absurd (Finset.mem_univ _) h), eq_bits, ite_eq_left rfl, one_mul]
    exact laneSum_eq_ofBool f

/-! ## The terms at the input that the tail builds -/

/-- **A fetched term of `router.cycles` holds iff its claim is the opening that `router.cycles`
sends**: at the input that the tail builds from `x` and any outputs `y`, `z` of `memory.read` and
`memory.value`, each of the nine terms `Imm`, `FallThroughPC`, `PCPlusImm`, `PC`, `Variant`,
`ShiftKind`, `AccessKind`, `KeyKind`, `Branch` holds iff the claim of that name in `x.fetched` is
the field of that name of `routerOpenings` at `(x, r₃)`.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::upstream_cells`
(lines 192-202) -/
theorem bytecodeTerm_router_iff (x : TailInput view shape) (y : ReadStageOutput admitted)
    (z : ValueOutput admitted) (bits : BitTable admitted) :
    let b := bytecodeInputOf x y z
    let v := routerOpenings bits x.x x.r₃
    (claimedValue b .imm = termTrueValue b bits .imm ↔ x.fetched.imm = v.imm) ∧
      (claimedValue b .fallThroughPC = termTrueValue b bits .fallThroughPC ↔
        x.fetched.fallThroughPC = v.fallThroughPC) ∧
      (claimedValue b .pcPlusImm = termTrueValue b bits .pcPlusImm ↔
        x.fetched.pcPlusImm = v.pcPlusImm) ∧
      (claimedValue b .pc = termTrueValue b bits .pc ↔ x.fetched.pc = v.pc) ∧
      (claimedValue b .variant = termTrueValue b bits .variant ↔
        x.fetched.variant = v.variant) ∧
      (claimedValue b .shiftKind = termTrueValue b bits .shiftKind ↔
        x.fetched.shiftKind = v.shiftKind) ∧
      (claimedValue b .accessKind = termTrueValue b bits .accessKind ↔
        x.fetched.accessKind = v.accessKind) ∧
      (claimedValue b .keyKind = termTrueValue b bits .keyKind ↔
        x.fetched.keyKind = v.keyKind) ∧
      (claimedValue b .branch = termTrueValue b bits .branch ↔ x.fetched.branch = v.branch) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := termTrueValue_router (bytecodeInputOf x y z) bits
  exact ⟨Iff.of_eq (congrArg _ h₁), Iff.of_eq (congrArg _ h₂), Iff.of_eq (congrArg _ h₃),
    Iff.of_eq (congrArg _ h₄), Iff.of_eq (congrArg _ h₅), Iff.of_eq (congrArg _ h₆),
    Iff.of_eq (congrArg _ h₇), Iff.of_eq (congrArg _ h₈), Iff.of_eq (congrArg _ h₉)⟩

/-- **The next term holds iff the `NextPC` claim is the opening that `router.cycles` sends**, at
the input that the tail builds from `x` and any outputs `y`, `z` of the memory stages. The final-PC
term of the claim cancels the final-PC term of the true value for every witness.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::upstream_cells` (line 197),
`crates/binary-jolt-verifier/src/stages/memory/bytecode/bytecode_read.rs::BytecodeReadAddress::new`
(lines 68-86) -/
theorem bytecodeTerm_next_iff (x : TailInput view shape) (y : ReadStageOutput admitted)
    (z : ValueOutput admitted) (bits : BitTable admitted) :
    claimedValue (bytecodeInputOf x y z) .next =
        termTrueValue (bytecodeInputOf x y z) bits .next ↔
      x.fetched.nextPC = (routerOpenings bits x.x x.r₃).nextPC := by
  rw [termTrueValue_next]
  exact add_left_inj _

/-- **The entry term holds iff the first cycle fetches the entry PC at `p`** (`EntryAt`), at the
input that the tail builds from `x` and any outputs `y`, `z` of the memory stages.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/bytecode_read.rs::BytecodeReadAddress::new`
(line 66) -/
theorem bytecodeTerm_entry_iff (x : TailInput view shape) (y : ReadStageOutput admitted)
    (z : ValueOutput admitted) (bits : BitTable admitted) :
    claimedValue (bytecodeInputOf x y z) .entry =
        termTrueValue (bytecodeInputOf x y z) bits .entry ↔ EntryAt admitted x.x bits := by
  rw [termTrueValue_entry]
  rfl

/-- **The membership term holds iff the final row is valid** (`FinalRowValid`), at the input that
the tail builds from `x` and any outputs `y`, `z` of the memory stages. The claim is one; the true
value is the lane sum of the final row, one at a valid row and zero at an invalid one or when the
final PC has no row.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/bytecode_read.rs:308-340`
(`BytecodeReadAddress::expected_in`) -/
theorem bytecodeTerm_kappa_iff (x : TailInput view shape) (y : ReadStageOutput admitted)
    (z : ValueOutput admitted) (bits : BitTable admitted) :
    claimedValue (bytecodeInputOf x y z) .kappa =
        termTrueValue (bytecodeInputOf x y z) bits .kappa ↔ FinalRowValid admitted := by
  rw [termTrueValue_kappa]
  unfold FinalRowValid
  cases admitted.pub.finalRow with
  | none => simp only [claimedValue, one_ne_zero, reduceCtorEq, false_and, exists_false]
  | some f =>
    simp only [claimedValue, Option.some.injEq, exists_eq_left']
    cases admitted.pub.valid f <;> simp [Tables.ofBool]

/-- **The ten fetched claims of `router.cycles` are its openings**: each claim of `c` that
`memory.bytecode` reads at `r₃` (`Imm`, `FallThroughPC`, `PCPlusImm`, `PC`, `NextPC`, `Variant`,
`ShiftKind`, `AccessKind`, `KeyKind`, `Branch`) is the value of that name in `v`.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::upstream_cells`
(lines 192-202) -/
structure FetchedAgree (c : Claims) (v : Values) : Prop where
  /-- `Imm`. -/
  imm : c.imm = v.imm
  /-- `FallThroughPC`. -/
  fallThroughPC : c.fallThroughPC = v.fallThroughPC
  /-- `PCPlusImm`. -/
  pcPlusImm : c.pcPlusImm = v.pcPlusImm
  /-- `PC`. -/
  pc : c.pc = v.pc
  /-- `NextPC`. -/
  nextPC : c.nextPC = v.nextPC
  /-- `Variant`. -/
  variant : c.variant = v.variant
  /-- `ShiftKind`. -/
  shiftKind : c.shiftKind = v.shiftKind
  /-- `AccessKind`. -/
  accessKind : c.accessKind = v.accessKind
  /-- `KeyKind`. -/
  keyKind : c.keyKind = v.keyKind
  /-- `Branch`. -/
  branch : c.branch = v.branch

/-- **The terms of `memory.bytecode` that no stage of the tail leaves**, in the form of
`TailInputHolds.bytecode` at outputs `y`, `z` of the memory stages: every term outside the read
and value groups holds iff the fetched claims of `router.cycles` are its openings, the first
cycle fetches the entry PC at `p`, and the final row is valid. The first is a claim about the
values that `router.cycles` sends. `EntryAt` is the claim that `router.slots` binds at `x` and
`router.cycles` passes on (`routerCyclesDeferredStage_post`). `FinalRowValid` depends on the public
program and on the final PC of the admitted proof header, which `Admitted.pubAt` places in the
public rows (`Verifier/Admit.lean`), and not on the committed data. -/
theorem bytecodeTerms_iff (x : TailInput view shape) (y : ReadStageOutput admitted)
    (z : ValueOutput admitted) (bits : BitTable admitted) :
    (∀ t, t.group ≠ some .read → t.group ≠ some .value →
        claimedValue (bytecodeInputOf x y z) t = termTrueValue (bytecodeInputOf x y z) bits t) ↔
      FetchedAgree x.fetched (routerOpenings bits x.x x.r₃) ∧ EntryAt admitted x.x bits ∧
        FinalRowValid admitted := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉⟩ := bytecodeTerm_router_iff x y z bits
  have hn := bytecodeTerm_next_iff x y z bits
  have he := bytecodeTerm_entry_iff x y z bits
  have hk := bytecodeTerm_kappa_iff x y z bits
  refine ⟨fun h => ⟨⟨h₁.mp (h .imm nofun nofun), h₂.mp (h .fallThroughPC nofun nofun),
      h₃.mp (h .pcPlusImm nofun nofun), h₄.mp (h .pc nofun nofun), hn.mp (h .next nofun nofun),
      h₅.mp (h .variant nofun nofun), h₆.mp (h .shiftKind nofun nofun),
      h₇.mp (h .accessKind nofun nofun), h₈.mp (h .keyKind nofun nofun),
      h₉.mp (h .branch nofun nofun)⟩, he.mp (h .entry nofun nofun), hk.mp (h .kappa nofun nofun)⟩,
    fun ⟨f, e, v⟩ t hr hv => ?_⟩
  cases t
  case imm => exact h₁.mpr f.imm
  case fallThroughPC => exact h₂.mpr f.fallThroughPC
  case pcPlusImm => exact h₃.mpr f.pcPlusImm
  case pc => exact h₄.mpr f.pc
  case variant => exact h₅.mpr f.variant
  case shiftKind => exact h₆.mpr f.shiftKind
  case accessKind => exact h₇.mpr f.accessKind
  case keyKind => exact h₈.mpr f.keyKind
  case branch => exact h₉.mpr f.branch
  case next => exact hn.mpr f.nextPC
  case entry => exact he.mpr e
  case kappa => exact hk.mpr v
  all_goals first | exact absurd rfl hr | exact absurd rfl hv

end BinaryJoltQed.Piop.Stages
