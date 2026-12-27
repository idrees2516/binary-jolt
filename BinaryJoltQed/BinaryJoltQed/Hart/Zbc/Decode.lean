import BinaryJoltQed.Ext.Zbc
import BinaryJoltQed.Refinement.Fetch

/-!
# Sail's decoder on the Zbc words

Sail decodes the three Zbc instructions itself
(`third-party/sail-riscv-lean/LeanRV64D/InstsEnd.lean::encdec_backwards`). The constructors are
`CLMUL`, `CLMULH` and `CLMULR`, each with fields `(rs2, rs1, rd)`. The decoder accepts `CLMUL` and
`CLMULH` when Zbc or Zbkc is enabled and `CLMULR` when Zbc is. The hart supports Zbc, and
`currentlyEnabled_Zbc` shows that Sail enables it in every state.

`ext_decode_encode` and `decode_of_ext_decode` state agreement on the three Zbc encodings
under `StateAgrees`. For the other five values of `funct3` at opcode `0x33` and `funct7 = 0x05`,
`decode` returns `none`. Sail returns `ILLEGAL` for 0. For 4 through 7 the Zbb guard raises an
assertion and Sail returns no instruction. `StateAgrees` cannot rule out this failure.
-/

open Sail Sail.ConcurrencyInterfaceV1 LeanRV64D LeanRV64D.Functions
open BinaryJoltQed.Rv64i (Reg State Window Word)
open BinaryJoltQed.Ext (RType)

namespace BinaryJoltQed.Full.Zbc

variable {K : Nat}

/-- Sail's `CLMUL`, `CLMULH` and `CLMULR` constructors take `(rs2, rs1, rd)`
(`third-party/sail-riscv-lean/LeanRV64D/Defs.lean::instruction`). -/
def Instr.toAst (i : Instr) : instruction :=
  match i.op with
  | .clmul => .CLMUL (.Regidx i.rs2, .Regidx i.rs1, .Regidx i.rd)
  | .clmulh => .CLMULH (.Regidx i.rs2, .Regidx i.rs1, .Regidx i.rd)
  | .clmulr => .CLMULR (.Regidx i.rs2, .Regidx i.rs1, .Regidx i.rd)

/-- Sail's `CLMUL`, `CLMULH` and `CLMULR` constructors distinguish all Zbc instructions. -/
theorem Instr.toAst_injective : Function.Injective Instr.toAst := by
  rintro ⟨op, rd, rs1, rs2⟩ ⟨op', rd', rs1', rs2'⟩ same
  cases op <;> cases op' <;> simp_all [Instr.toAst]

/-- Sail's hart supports Zbc
(`third-party/sail-riscv-lean/LeanRV64D/Extensions.lean::hartSupports`). -/
theorem hartSupports_Zbc : hartSupports extension.Ext_Zbc = true := by
  simp [hartSupports]

/-- Sail enables Zbc in every state, whatever `misa` holds
(`third-party/sail-riscv-lean/LeanRV64D/Types.lean::currentlyEnabled`). -/
theorem currentlyEnabled_Zbc (s : SailState) :
    currentlyEnabled extension.Ext_Zbc s = .ok true s := by
  unfold currentlyEnabled
  simp only [hartSupports_Zbc, pure, EStateM.pure]

/-- The message from the fallback branch of Sail's `currentlyEnabled` for the missing B case. -/
def zbbAssertion : String :=
  "Pattern match failure at extensions/Zicsr/zicsr_insts.sail:12.0-12.69"

/-- The hart in `sail-import/rv64d_jolt.json` supports neither Zbb nor B. Since
`hartSupports Ext_Zbb` is false, Sail evaluates `currentlyEnabled Ext_B`. The generated
`currentlyEnabled` has no B case, so the guard fails in every state. -/
theorem currentlyEnabled_Zbb (s : SailState) :
    currentlyEnabled .Ext_Zbb s = .error (.Assertion zbbAssertion) s := by
  have missing : currentlyEnabled .Ext_B s = .error (.Assertion zbbAssertion) s := by
    unfold currentlyEnabled
    rfl
  unfold currentlyEnabled
  simp [hartSupports, orM, toBool, bind, EStateM.bind, pure, EStateM.pure, missing]

private theorem reg_pure (r : Reg) : encdec_reg_backwards r = pure (.Regidx r) := by
  simp [encdec_reg_backwards, Functions.not, Functions.base_E_enabled, Sail.BitVec.extractLsb,
    Functions.regidx_bit_width, BitVec.extractLsb]

open Lean in
/-- The left side of an equation `l = r`, a disequation `l ≠ r` or a negation `¬ l = r`, with the
function that puts a new left side in its place. -/
private def decoderSide (body : Expr) : Option (Expr × (Expr → Expr)) :=
  let body := body.cleanupAnnotations
  let (outer, inner) := if body.isAppOfArity ``Not 1 then
      (mkNot, body.appArg!.cleanupAnnotations)
    else (id, body)
  if inner.isAppOfArity ``Eq 3 || inner.isAppOfArity ``Ne 3 then
    let args := inner.getAppArgs
    args[1]?.map fun l => (l, fun l' => outer (mkAppN inner.getAppFn (args.set! 1 l')))
  else none

open Lean Meta Elab Tactic in
/-- Replace the left side `l` of the target `∀ xs, l = r` (or `≠`, or `¬ =`) by `whnfCore l`.
After a clause of Sail's decoder returns `none`, this steps to the next clause without visiting
the rest of the decoder. -/
local elab "decoder_next" : tactic => liftMetaTactic1 fun g => do
  let target := (← instantiateMVars (← g.getType)).cleanupAnnotations
  let t ← forallTelescope target fun xs body => do
    let some (l, put) := decoderSide body | throwError "decoder_next: expected an equation"
    let l ← whnfCore l
    mkForallFVars xs (put l)
  g.replaceTargetDefEq t

open Lean Meta Elab Tactic in
/-- Run `tac` if the left side `l` of the target `∀ xs, l = r` (or `≠`, or `¬ =`) is an
application of `c`, or with a number `i`, if argument `i` of `l`, counted from zero, is; fail
otherwise. -/
local elab "decoder_at " c:ident i:(num)? " => " tac:tacticSeq : tactic => withMainContext do
  let name ← realizeGlobalConstNoOverload c
  let target := (← instantiateMVars (← getMainTarget)).cleanupAnnotations
  let ok ← forallTelescope target fun _ body => do
    let some (l, _) := decoderSide body | return false
    let e := match i with
      | some n => l.getAppArgs[n.getNat]?.getD l
      | none => l
    return e.getAppFn.isConstOf name
  unless ok do throwError "decoder_at: no {name} at the head"
  evalTactic tac

open Lean Elab Tactic in
/-- Run `tac` until it fails, at most `n` times. A loop, unlike `repeat`, nests no tactic frames,
so walking the decoder's clauses needs no extra recursion depth. -/
local elab "decoder_walk " n:num " => " tac:tacticSeq : tactic => do
  let mut steps := 0
  let mut going := true
  while going && steps < n.getNat do
    let saved ← saveState
    try
      evalTactic tac
      steps := steps + 1
    catch _ =>
      saved.restore
      going := false

private theorem regs_match (r : Reg) : encdec_reg_backwards_matches r = true := by rfl

private theorem uop_match : encdec_uop_backwards_matches 51#7 = false := by decide

private theorem zbc_enabled : currentlyEnabled .Ext_Zbc = pure true :=
  funext currentlyEnabled_Zbc

private theorem zbb_assertion :
    currentlyEnabled .Ext_Zbb = EStateM.throw (.Assertion zbbAssertion) :=
  funext fun s => currentlyEnabled_Zbb s

private theorem throw_bind {α β : Type} (e : Sail.Error exception) (k : α → SailM β) :
    (EStateM.throw e >>= k : SailM β) = EStateM.throw e := rfl

private theorem bind_pure_apply {α β : Type} (a : α) (k : α → SailM β) (s : SailState) :
    (pure a >>= k) s = k a s := rfl

private theorem throw_bind_apply {α β : Type} (e : Sail.Error exception) (k : α → SailM β)
    (s : SailState) : (EStateM.throw e >>= k : SailM β) s = EStateM.throw e s := rfl

/-- Evaluate one guard or one action of Sail's decoder from facts about the word's fields. -/
local macro "decoder_eval " "[" facts:term,* "]" : conv => do
  let facts ← facts.getElems.mapM fun t => `(Lean.Parser.Tactic.simpLemma| $t:term)
  `(conv| simp only [Decode.landingPad_disabled, pure_bind, Bool.false_and, Bool.true_and,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, reg_pure, regs_match,
    uop_match, BitVec.reduceBEq, zbc_enabled, zbb_assertion, throw_bind, orM, toBool,
    $facts,*])

/-- Take one step of Sail's decoder on the left side: decide an `if`, evaluate a `bind`'s action,
or pass a `pure` or `throw` action to its continuation. -/
local macro "decoder_step " "[" facts:term,* "]" : tactic => `(tactic|
  (first
    | decoder_at ite =>
        first
          | refine (congrFun (ite_eq_right_of_eq_false _ _ ?_) _).trans ?_
            · conv_lhs => decoder_eval [$facts,*]
          | refine (congrFun (ite_eq_left_of_eq_true _ _ ?_) _).trans ?_
            · conv_lhs => decoder_eval [$facts,*]
    | decoder_at Pure.pure 4 => refine (bind_pure_apply _ _ _).trans ?_
    | decoder_at EStateM.throw 4 => refine (throw_bind_apply _ _ _).trans ?_
    | decoder_at Bind.bind => conv_lhs => arg @5; decoder_eval [$facts,*]
   decoder_next))

private theorem decode_fields (s : SailState) (bits : BitVec 32)
    (op : Sail.BitVec.extractLsb bits 6 0 = 51#7)
    (f7 : Sail.BitVec.extractLsb bits 31 25 = 5#7) :
    ext_decode bits s =
      let f := RType.ofWord bits
      if f.funct3 = 0 then .ok (.ILLEGAL bits) s
      else if let some o := Op.ofFunct3? f.funct3 then
        .ok (Instr.toAst ⟨o, f.rd, f.rs1, f.rs2⟩) s
      else .error (.Assertion zbbAssertion) s := by
  have ne (v : BitVec 32) (h : Sail.BitVec.extractLsb v 6 0 ≠ 51#7) :
      (bits == v) = false := by
    simp only [beq_eq_false_iff_ne]
    rintro rfl
    contradiction
  have words := And.intro (ne 0x8330000F#32 (by decide)) <| And.intro (ne 0x73#32 (by decide)) <|
    And.intro (ne 0x30200073#32 (by decide)) <| And.intro (ne 0x10200073#32 (by decide)) <|
    And.intro (ne 0x00100073#32 (by decide)) (ne 0x10500073#32 (by decide))
  have choices : ∀ x : BitVec 3, x = 0#3 ∨ x = 1#3 ∨ x = 2#3 ∨ x = 3#3 ∨
      x = 4#3 ∨ x = 5#3 ∨ x = 6#3 ∨ x = 7#3 := by decide
  have field : (RType.ofWord bits).funct3 = Sail.BitVec.extractLsb bits 14 12 := rfl
  rcases choices (Sail.BitVec.extractLsb bits 14 12) with h|h|h|h|h|h|h|h <;>
  · unfold ext_decode encdec_backwards
    decoder_next
    decoder_walk 400 => decoder_step [op, f7, h, words]
    simp only [field, h]
    rfl

/-- Sail decodes the word of a Zbc instruction to its Sail instruction and changes no state
(`third-party/sail-riscv-lean/LeanRV64D/DecodeExt.lean::ext_decode`). -/
theorem ext_decode_encode {w : Window K} {σ : State K} {s : SailState}
    (_agrees : StateAgrees w σ s) (i : Instr) : ext_decode i.encode s = .ok i.toAst s := by
  have fields : RType.ofWord i.encode =
      ⟨funct7, i.rs2, i.rs1, i.op.funct3, i.rd, opcode⟩ := RType.ofWord_encode _
  rw [decode_fields s _ (congrArg RType.opcode fields) (congrArg RType.funct7 fields), fields]
  obtain ⟨op, rd, rs1, rs2⟩ := i
  cases op <;> rfl

/-- Keep one copy of the remaining decoder when both branches continue at the same clause. -/
private theorem factor_skip {p : Prop} [Decidable p] {x y : SailM (Option instruction)}
    {f : Option instruction → SailM instruction} {v : instruction}
    (rest : ∀ s t, ((if p then x else y) >>= f) s ≠ .ok v t) :
    ∀ s t, (if p then x >>= f else y >>= f) s ≠ .ok v t := by
  split <;> simpa only [*, ↓reduceIte] using rest

private theorem lpad_skip {α : Type} {f : Bool → SailM α} {v : α}
    (rest : ∀ s t, f false s ≠ .ok v t) :
    ∀ s t, (currentlyEnabled .Ext_Zicfilp >>= f) s ≠ .ok v t := by
  rw [Decode.landingPad_disabled, pure_bind]
  exact rest

private theorem skip_clause {x : SailM (Option instruction)}
    {f : Option instruction → SailM instruction} {ast : instruction}
    (hit : ∀ a, f (.some a) = pure a)
    (miss : ∀ s t, x s ≠ .ok (.some ast) t) (rest : ∀ s t, f .none s ≠ .ok ast t) :
    ∀ s t, (x >>= f) s ≠ .ok ast t := by
  intro s t
  simp only [bind, EStateM.bind]
  cases h : x s with
  | error => simp
  | ok a u =>
    cases a with
    | none => exact rest u t
    | some a =>
      change f (.some a) u ≠ .ok ast t
      rw [hit]
      intro eq
      change EStateM.Result.ok a u = _ at eq
      cases eq
      exact miss s _ h

private theorem miss_bind {α β : Type} {x : SailM α} {f : α → SailM β} {v : β}
    (next : ∀ a s t, f a s ≠ .ok v t) : ∀ s t, (x >>= f) s ≠ .ok v t := by
  intro s t
  simp only [bind, EStateM.bind]
  cases x s with
  | error => simp
  | ok a u => exact next a u t

private theorem miss_if {α : Type} {p : Prop} [Decidable p] {x y : SailM α} {v : α}
    (yes : ∀ s t, x s ≠ .ok v t) (no : ∀ s t, y s ≠ .ok v t) :
    ∀ s t, (if p then x else y) s ≠ .ok v t := by
  split <;> assumption

private theorem miss_pure {α : Type} {a v : α} (ne : a ≠ v) :
    ∀ s t, (pure a : SailM α) s ≠ .ok v t := by
  simp [pure, EStateM.pure, ne]

private theorem other_fields (bits : BitVec 32) (i : Instr)
    (other : ¬ ((RType.ofWord bits).opcode = opcode ∧ (RType.ofWord bits).funct7 = funct7)) :
    ∀ s t, ext_decode bits s ≠ .ok i.toAst t := by
  have guard (v : BitVec 3) :
      ((Sail.BitVec.extractLsb bits 31 25 == 5#7) &&
       ((Sail.BitVec.extractLsb bits 14 12 == v) &&
        (Sail.BitVec.extractLsb bits 6 0 == 51#7))) = false := by
    apply Bool.eq_false_of_not_eq_true
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact fun h => other ⟨h.2.2, h.1⟩
  unfold ext_decode encdec_backwards
  decoder_next
  decoder_walk 400 =>
    first
      | decoder_at currentlyEnabled 4 => refine lpad_skip ?_
      | decoder_at ite => refine factor_skip ?_
      | decoder_at Bind.bind =>
          refine skip_clause ?_ ?_ ?_
          · intro a
            rfl
          · simp only [guard, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            repeat' first
              | with_reducible refine miss_if ?_ ?_
              | (with_reducible refine miss_bind ?_; intro a)
              | with_reducible refine miss_pure ?_
            all_goals
              cases h : i.op <;> simp only [Instr.toAst, h, ne_eq, reduceCtorEq,
                not_false_eq_true, Option.some.injEq]
    decoder_next
  refine miss_pure ?_
  cases h : i.op <;> simp only [Instr.toAst, h, ne_eq, reduceCtorEq, not_false_eq_true]

/-- Sail decodes a word to a Zbc Sail instruction only from that instruction's encoding
(`third-party/sail-riscv-lean/LeanRV64D/DecodeExt.lean::ext_decode`). So a word that `decode`
rejects never executes as `CLMUL`, `CLMULH` or `CLMULR` in Sail. -/
theorem decode_of_ext_decode {w : Window K} {σ : State K} {s : SailState}
    (_agrees : StateAgrees w σ s) {bits : BitVec 32} {i : Instr}
    (decoded : ext_decode bits s = .ok i.toAst s) : decode bits = some i := by
  by_cases fields : (RType.ofWord bits).opcode = opcode ∧ (RType.ofWord bits).funct7 = funct7
  · rw [decode_fields s bits fields.1 fields.2] at decoded
    simp only [decode, fields]
    dsimp only at decoded
    split at decoded
    · cases h : i.op <;> simp [Instr.toAst, h] at decoded
    · split at decoded
      · rename_i op h
        rw [h, Option.map_some]
        exact congrArg some (Instr.toAst_injective (EStateM.Result.ok.inj decoded).1)
      · contradiction
  exact (other_fields bits i fields s s decoded).elim

/-- For opcode `0x33` and `funct7 = 0x05`, Sail's `encdec_backwards` falls through to `ILLEGAL`
when `funct3 = 0`. Values 4 through 7 match `MIN`, `MINU`, `MAX` and `MAXU`, respectively.
All four patterns propagate the assertion from `currentlyEnabled Ext_Zbb`. For example,
`0x0a004033` triggers it in the `MIN` clause. Both outcomes preserve the input state. -/
theorem ext_decode_of_funct3 {w : Window K} {σ : State K} {s : SailState}
    (_agrees : StateAgrees w σ s) {bits : BitVec 32} (op : (RType.ofWord bits).opcode = opcode)
    (f7 : (RType.ofWord bits).funct7 = funct7) (f3 : (RType.ofWord bits).funct3 ∉ [1, 2, 3]) :
    ext_decode bits s =
      if (RType.ofWord bits).funct3 = 0 then .ok (.ILLEGAL bits) s
      else .error (.Assertion zbbAssertion) s := by
  have none : Op.ofFunct3? (RType.ofWord bits).funct3 = none := by
    revert f3
    generalize (RType.ofWord bits).funct3 = f
    revert f
    decide
  rw [decode_fields s bits op f7]
  simp only [none]

end BinaryJoltQed.Full.Zbc
