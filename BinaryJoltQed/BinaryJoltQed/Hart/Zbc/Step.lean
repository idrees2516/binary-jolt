import BinaryJoltQed.Hart.Zbc.Decode
import BinaryJoltQed.Spec.Defs.Relation
import BinaryJoltQed.Machine.Run.Proofs.Retirement

/-!
# A Sail step of a Zbc instruction

`carryless_mul_eq` and `carryless_mulr_eq` relate Sail's carry-less multiplications to `product`.
`execute_run` describes how each Sail execute clause reads `rs1` and `rs2`, sends the selected
64 bits of the product to `wX_bits` and returns `RETIRE_SUCCESS`.

`retires` and `stateAgrees_step` are the two directions of the step agreement. Sail retires every
Zbc word that it fetches from a state that `StateAgrees` with `σ`, and every next state of such a
retiring step agrees with `step`. Zbc is the path `none` of `InstructionSet.RetiresBy`, which is
`Spec.Retires`. `stateAgrees_of_rd_eq_zero` and `stateAgrees_of_rd_ne_zero` spell out the two
destinations, and `rX_bits_rd_of_retires` gives the value that Sail writes to a nonzero `rd`.

The machine models the PC, general-purpose registers and RAM. Sail's `try_step` also sets
`minstret_increment`, calls `run_hart_active` to write `nextPC` and may increment `minstret`
on retirement.
-/

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions
open BinaryJoltQed.Rv64i (Reg State Window Word)

namespace BinaryJoltQed.Full.Zbc

variable {K : Nat}

/-- Sail's inclusive loop computes a projection of the fold when each update commutes with it. -/
private theorem loop_project {α : Type} (project : BitVec 128 → α)
    (body : Int → α → α) (left right : Word)
    (step_eq : ∀ (j : Nat), j < 64 → ∀ acc, body j (project acc) =
      project (if left.getLsbD j then acc ^^^ (right.setWidth 128 <<< j) else acc)) :
    (forIn [0:63:1]i (project 0) (fun j acc => pure (.yield (body j acc))) : Id α) =
      project (product right left) := by
  let f := fun (j : Int) (_ : j ∈ [0:63:1]i) (acc : α) =>
    (pure (ForInStep.yield (body j acc)) : Id (ForInStep α))
  have loop (n j : Nat) (sum : j + n = 64) (acc : BitVec 128) :
      IntRange.forIn'.loop [0:63:1]i f (project acc) j (by simp) =
        project ((List.range' j n).foldl
          (fun a b => if left.getLsbD b then a ^^^ (right.setWidth 128 <<< b) else a) acc) := by
    induction n generalizing j acc with
    | zero =>
      rw [IntRange.forIn'.loop.eq_1, dite_eq_right (by simp [Membership.mem]; omega)]
      rfl
    | succ n ih =>
      rw [IntRange.forIn'.loop.eq_1, dite_eq_left (by simp [Membership.mem]; omega)]
      simp only [f, pure_bind, step_eq j (by omega), List.range'_succ, List.foldl_cons]
      exact ih (j + 1) (by omega) _
  unfold product
  rw [List.range_eq_range']
  exact loop 64 0 rfl 0

private theorem access_bit (a : Word) (j : Nat) (hj : j < 64) :
    (Sail.BitVec.access a j == 1#1) = a.getLsbD j := by
  rw [Sail.BitVec.access, getElem!_pos a j hj, ← BitVec.getLsbD_eq_getElem]
  cases a.getLsbD j <;> rfl

/-- Sail's carry-less product of two words is `product`
(`third-party/sail-riscv-lean/LeanRV64D/Arithmetic.lean::carryless_mul`). Sail loops over the bits
of its first argument, so the proof needs `product_comm`. -/
theorem carryless_mul_eq (left right : Word) :
    carryless_mul left right = product left right := by
  rw [product_comm]
  refine loop_project id (fun j a => if Sail.BitVec.access left j.toNat == 1#1 then
    a ^^^ (right.setWidth 128 <<< j) else a) left right ?_
  intro j hj a
  rw [Int.toNat_natCast, access_bit left j hj]
  rfl

/-- Sail's reversed carry-less product of two words is the `clmulr` projection of `product`
(`third-party/sail-riscv-lean/LeanRV64D/Arithmetic.lean::carryless_mulr`). -/
theorem carryless_mulr_eq (left right : Word) :
    carryless_mulr left right = Op.clmulr.project (product left right) := by
  rw [product_comm]
  refine loop_project Op.clmulr.project (fun j a => if Sail.BitVec.access left j.toNat == 1#1
    then a ^^^ (right >>> ((64 : Int) - j - 1)) else a) left right ?_
  intro j hj a
  rw [Int.toNat_natCast, access_bit left j hj]
  split
  · have shift (n : Nat) : (right >>> (n : Int)) = right >>> n := by
      cases n with
      | zero => change right <<< 0 = right >>> 0; simp
      | succ n => rfl
    rw [show (64 : Int) - j - 1 = ↑(63 - j : Nat) by omega, shift]
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [Op.project, BitVec.getLsbD_xor, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
    simp [hk, show 63 + k < 128 by omega, show ¬ 63 + k < j by omega,
      show 63 - j + k < 128 by omega, show 63 + k - j = 63 - j + k by omega]
  · rfl

/-- Sail's execute clause of a Zbc instruction reads `rs1` and `rs2`, writes the operation's
projection of their product to `rd` and retires
(`third-party/sail-riscv-lean/LeanRV64D/InstsEnd.lean::execute_CLMUL`,
`third-party/sail-riscv-lean/LeanRV64D/InstsEnd.lean::execute_CLMULH` and
`third-party/sail-riscv-lean/LeanRV64D/InstsEnd.lean::execute_CLMULR`). With `rd = 0`,
`stateAfterWrite` leaves the registers unchanged. -/
theorem execute_run (i : Instr) (s : SailState) (left right : Word)
    (first : rX_bits (.Regidx i.rs1) s = .ok left s)
    (second : rX_bits (.Regidx i.rs2) s = .ok right s) :
    execute i.toAst s =
      .ok RETIRE_SUCCESS
        (stateAfterWrite s (.Regidx i.rd) (i.op.project (product left right))) := by
  have low (p : BitVec 128) :
      Sail.BitVec.extractLsb p (↑Functions.xlen - 1 : Int).toNat 0 = p.setWidth 64 :=
    (BitVec.setWidth_eq_extractLsb' (by decide)).symm
  have high (p : BitVec 128) :
      Sail.BitVec.extractLsb p (2 * ↑Functions.xlen - 1 : Int).toNat Functions.xlen =
        (p >>> 64).setWidth 64 := by
    change p.extractLsb' 64 64 = _
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  obtain ⟨op, rd, rs1, rs2⟩ := i
  cases op <;>
    simp only [Instr.toAst, execute, execute_CLMUL, execute_CLMULH, execute_CLMULR,
      bind, EStateM.bind, first, second, pure, EStateM.pure, wX_bits_stateAfterWrite,
      carryless_mul_eq, carryless_mulr_eq, Op.project, low, high]

private theorem retire_step {w : Window K} {σ : State K} {s : SailState} {bits : BitVec 32} {i : Instr}
    (agrees : StateAgrees w σ s) (fetches : FetchesWord s σ.pc bits)
    (decoded : decode bits = some i) :
    ∃ t, Spec.Retires s t ∧ StateAgrees w (step i σ) t := by
  obtain rfl := decode_eq_some_iff.mp decoded
  -- The empty program lets us reuse writeback and finish without assuming a code image.
  have rep : Rv64i.Represents (fun _ => none) (fun _ => none) w σ s :=
    represents_iff_stateAgrees.mpr ⟨agrees, by simp, by simp [Rv64i.CodeIntact]⟩
  obtain ⟨inc, hinc⟩ := WholeRun.exists_should_inc s agrees.inv
  have flag := rep.setAux Register.minstret_increment inc (Or.inr (Or.inl rfl))
  have fetched := fetch_same agrees (represents_iff_stateAgrees.mp flag).1 rfl fetches
  have hd := ext_decode_encode (represents_iff_stateAgrees.mp flag).1 i
  have pre := rep.prelude inc
  have he := execute_run i _ _ _ (pre.read i.rs1) (pre.read i.rs2)
  obtain ⟨post, next⟩ := Rv64i.writeback_simulates pre i.rd (i.result σ)
    Std.ExtDHashMap.get?_insert_self
  obtain ⟨t, finish, final⟩ := Rv64i.Represents.finish post (zero_extend (m := 32) i.encode)
    (step i σ).pc next
  refine ⟨t, ⟨agrees.inv.active, ⟨Step.setReg s Register.minstret_increment inc,
    zero_extend (m := 32) i.encode,
    stateAfterWrite (Step.preludeState s inc σ.pc 4) (.Regidx i.rd) (i.result σ), ?_, ?_⟩,
    ?_⟩, (represents_iff_stateAgrees.mp final).1⟩
  · simp only [Spec.prepareRetirement, bind, EStateM.bind,
      readReg_eq_of_get? _ s _ agrees.inv.machine, hinc, Step.writeReg_run]
  · exact Machine.Run.active_retired flag.inv _ flag.pc _ _ fetched hd he
  · rw [Step.try_step_base 0 s agrees.inv inc hinc σ.pc agrees.pc _ _ fetched hd]
    unfold Step.executeAndFinish Step.executeFull
    simp only [bind, EStateM.bind, he, RETIRE_SUCCESS, pure, EStateM.pure]
    exact finish

/-- Sail retires every Zbc word that it fetches from a state that agrees with a machine state
(`third-party/sail-riscv-lean/LeanRV64D/Step.lean::try_step`). The instruction needs no window or
operand condition, and `FetchesWord` already covers the fetch. -/
theorem retires {w : Window K} {σ : State K} {s : SailState} {bits : BitVec 32} {i : Instr}
    (agrees : StateAgrees w σ s) (fetches : FetchesWord s σ.pc bits)
    (decoded : decode bits = some i) : ∃ s', Spec.Retires s s' := by
  obtain ⟨t, retired, _⟩ := retire_step agrees fetches decoded
  exact ⟨t, retired⟩

/-- If Sail's `try_step` retires a fetched Zbc instruction from a state agreeing with `σ`,
the next Sail state agrees with `step i σ`. -/
theorem stateAgrees_step {w : Window K} {σ : State K} {s s' : SailState} {bits : BitVec 32}
    {i : Instr} (agrees : StateAgrees w σ s) (fetches : FetchesWord s σ.pc bits)
    (decoded : decode bits = some i) (retired : Spec.Retires s s') :
    StateAgrees w (step i σ) s' := by
  obtain ⟨t, run, next⟩ := retire_step agrees fetches decoded
  obtain rfl := (EStateM.Result.ok.inj (run.2.2.symm.trans retired.2.2)).2
  exact next

/-- When `try_step` retires a Zbc instruction with `rd = 0`, the modeled PC advances by 4
and the modeled general-purpose registers and RAM stay unchanged. Sail also writes `nextPC`
and `minstret_increment`. -/
theorem stateAgrees_of_rd_eq_zero {w : Window K} {σ : State K} {s s' : SailState}
    {bits : BitVec 32} {i : Instr} (agrees : StateAgrees w σ s)
    (fetches : FetchesWord s σ.pc bits) (decoded : decode bits = some i)
    (retired : Spec.Retires s s') (zero : i.rd = 0) :
    StateAgrees w { σ with pc := σ.pc + 4 } s' := by
  have next := stateAgrees_step agrees fetches decoded retired
  rwa [step_of_rd_eq_zero i σ zero] at next

/-- When `try_step` retires a Zbc instruction with `rd ≠ 0`, the modeled machine writes the result
to `rd` and advances the PC by 4. The other modeled registers and RAM stay unchanged.
Sail also writes `nextPC` and `minstret_increment`. -/
theorem stateAgrees_of_rd_ne_zero {w : Window K} {σ : State K} {s s' : SailState}
    {bits : BitVec 32} {i : Instr} (agrees : StateAgrees w σ s)
    (fetches : FetchesWord s σ.pc bits) (decoded : decode bits = some i)
    (retired : Spec.Retires s s') (nonzero : i.rd ≠ 0) :
    StateAgrees w
      { σ with
        pc := σ.pc + 4
        regs := fun r => if r = i.rd then i.result σ else σ.regs r } s' := by
  have next := stateAgrees_step agrees fetches decoded retired
  rwa [step_of_rd_ne_zero i σ nonzero] at next

/-- After retirement, `rX_bits` reads the selected bits of the old operands' product from
a nonzero `rd`, even if `rd` aliases a source. -/
theorem rX_bits_rd_of_retires {w : Window K} {σ : State K} {s s' : SailState}
    {bits : BitVec 32} {i : Instr} (agrees : StateAgrees w σ s)
    (fetches : FetchesWord s σ.pc bits) (decoded : decode bits = some i)
    (retired : Spec.Retires s s') (nonzero : i.rd ≠ 0) :
    rX_bits (.Regidx i.rd) s' = .ok (i.op.project (product (σ.read i.rs1) (σ.read i.rs2))) s' := by
  have value := (stateAgrees_step agrees fetches decoded retired).regs i.rd nonzero
  rwa [read_step_rd i σ nonzero] at value

end BinaryJoltQed.Full.Zbc
