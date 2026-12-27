/-
Adapted from LayerZero-Labs/jolt-qed (revision in THIRD_PARTY_NOTICES.md):
  JoltBytecode/Decode/Agreement.lean
  JoltBytecode/Decode/ProofSupport.lean
Licensed under the Apache License, Version 2.0 (LICENSE-APACHE at the repository root).
Changes: `decode_opcode` moved here from `Hart/Agreement.lean`. `decode_matched` decodes as
`decode32_case` does, then compares the decoded fields by rewriting with the field lemmas
`decoded_rd` to `decoded_funct3_bits`, which are new, instead of a `simp` call over the goal.
-/
import BinaryJoltQed.Hart.Decode

/-!
# Decoder tactics for the agreement proofs

`decode_opcode` proves Sail's decoder equation up to the guards that the instructions of one
opcode share. `decode_matched` finishes Sail's decoder on one instruction word and proves that
the decoded Sail instruction is the one that `Decode.joltDecode` stands for. It rewrites each
decoded field to the field that `Decode.joltDecode` reads (`decoded_rd`, `decoded_aq`,
`decoded_funct3_bits`) and then compares the two instructions by unfolding
`RiscvInstruction.Matches`, without a `simp` call over the whole goal.
-/

open Sail Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
  LeanRV64D LeanRV64D.Functions

namespace Decode

open private prepareDecoderFields reduceDecoder decoderRunProofs from BinaryJoltQed.Hart.Decode

open Lean Meta Elab Tactic in
/-- Prove the decoder equation up to the first guard that needs a function field.
Each opcode supplies the number of shared steps in Sail's decoder. Each step calls
`reduceDecoder` once. The kernel checks the resulting chain of equalities. -/
elab "decode_opcode " steps:num : tactic => do
  prepareDecoderFields
  let goal ← getMainGoal
  goal.withContext do
    let target ← goal.getType
    let ty := target.getAppArgs[0]!
    let predicate := target.getAppArgs[1]!
    let some (_, left, _) := predicate.bindingBody!.eq? | throwError "expected a decoder equation"
    let state := left.getAppArgs[1]!
    let mut facts := #[]
    for decl in ← getLCtx do
      if decl.type.eq?.isSome then facts := facts.push decl.toExpr
    for name in [``landingPad_disabled, ``csr_enabled] do
      facts := facts.push (← mkCongrFun (mkConst name) state)
    let level ← getLevel ty
    let mut cursor := left
    let mut proof ← mkEqRefl left
    for _ in [:steps.getNat] do
      setGoals [goal]
      let (next, step) ← reduceDecoder cursor facts
      proof := mkApp6 (mkConst ``Eq.trans [level]) ty left cursor next proof step
      cursor := next
    goal.assign (mkApp4 (mkConst ``Subtype.mk [level]) ty predicate cursor proof)
    setGoals []

/-- Sail's register decoder `encdec_reg_backwards` returns bits 11:7 of the word as the
destination register, the field that `Decode.rd` reads.
`third-party/sail-riscv-lean/LeanRV64D/Types.lean::encdec_reg_backwards` -/
theorem decoded_rd (w : BitVec 32) :
    regidx.Regidx (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb w 11 7)
        (Functions.regidx_bit_width -i 1) 0) = rd w := by
  show regidx.Regidx (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb w 11 7) 4 0) =
    regidx.Regidx (w.extractLsb 11 7)
  congr 1
  decoder_omega

/-- Sail's first source register is bits 19:15 of the word, the field that `Decode.rs1` reads.
`third-party/sail-riscv-lean/LeanRV64D/Types.lean::encdec_reg_backwards` -/
theorem decoded_rs1 (w : BitVec 32) :
    regidx.Regidx (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb w 19 15)
        (Functions.regidx_bit_width -i 1) 0) = rs1 w := by
  show regidx.Regidx (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb w 19 15) 4 0) =
    regidx.Regidx (w.extractLsb 19 15)
  congr 1
  decoder_omega

/-- Sail's second source register is bits 24:20 of the word, the field that `Decode.rs2` reads.
`third-party/sail-riscv-lean/LeanRV64D/Types.lean::encdec_reg_backwards` -/
theorem decoded_rs2 (w : BitVec 32) :
    regidx.Regidx (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb w 24 20)
        (Functions.regidx_bit_width -i 1) 0) = rs2 w := by
  show regidx.Regidx (Sail.BitVec.extractLsb (Sail.BitVec.extractLsb w 24 20) 4 0) =
    regidx.Regidx (w.extractLsb 24 20)
  congr 1
  decoder_omega

/-- Sail reads a one-bit field as a Boolean that is true exactly when the bit is set.
`third-party/sail-riscv-lean/LeanRV64D/Prelude.lean::bool_bit_backwards` -/
theorem decoded_bool_bit : ∀ x : BitVec 1, bool_bit_backwards x = x.getLsbD 0 := by decide

/-- Sail's acquire flag of an atomic instruction is bit 26 of the word, the flag that
`Decode.joltDecode` passes to LR, SC and the AMOs. -/
theorem decoded_aq (w : BitVec 32) :
    bool_bit_backwards (Sail.BitVec.extractLsb w 26 26) = w.getLsbD 26 := by
  rw [decoded_bool_bit]
  simp only [Sail.BitVec.extractLsb, zero_lt_one, BitVec.getLsbD_eq_getElem,
    BitVec.getElem_extract, add_zero, Nat.reduceLT]

/-- Sail's release flag of an atomic instruction is bit 25 of the word, the flag that
`Decode.joltDecode` passes to LR, SC and the AMOs. -/
theorem decoded_rl (w : BitVec 32) :
    bool_bit_backwards (Sail.BitVec.extractLsb w 25 25) = w.getLsbD 25 := by
  rw [decoded_bool_bit]
  simp only [Sail.BitVec.extractLsb, zero_lt_one, BitVec.getLsbD_eq_getElem,
    BitVec.getElem_extract, add_zero, Nat.reduceLT]

/-- The bits of funct3 that Sail decodes separately, as fields of the value `k` that
`Decode.funct3` reads: bits 13:12 give the access width of loads, stores and atomics, bit 14
the unsigned flag of loads, and bit 12 the unsigned flag of divisions. -/
theorem decoded_funct3_bits (w : BitVec 32) (k : Nat)
    (h : (Sail.BitVec.extractLsb w 14 12).toNat = k) :
    Sail.BitVec.extractLsb w 13 12 = (BitVec.ofNat 3 k).extractLsb 1 0 ∧
      Sail.BitVec.extractLsb w 14 14 = (BitVec.ofNat 3 k).extractLsb 2 2 ∧
      Sail.BitVec.extractLsb w 12 12 = (BitVec.ofNat 3 k).extractLsb 0 0 := by
  subst h
  refine ⟨?_, ?_, ?_⟩ <;> decoder_omega

open Lean Meta Elab Tactic in
/-- Rewrite the decoded fields of the Sail instruction in a goal `Step.Matches i ast` for the
word `w`, then close the goal by unfolding `RiscvInstruction.Matches`. The rewrites are the
three register fields, the two atomic flags, the funct3 bits from a hypothesis
`(Sail.BitVec.extractLsb w 14 12).toNat = k`, and a CSR address hypothesis
`Sail.BitVec.extractLsb w 31 20 = c.address`.
Cost: one scan of the n hypotheses, at most n + 5 rewrites, each one `kabstract` over the goal,
then at most three `exact` attempts, each one definitional unfolding of the goal. -/
private def matchDecodedFields (w : Expr) : TacticM Unit := withMainContext do
  let mut proofs := #[]
  for n in [``decoded_rd, ``decoded_rs1, ``decoded_rs2, ``decoded_aq, ``decoded_rl] do
    proofs := proofs.push (mkApp (mkConst n) w)
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let some (_, l, r) := d.type.eq? | continue
    if l.isAppOfArity ``BitVec.toNat 2 then
      let x := l.appArg!
      if x.isAppOfArity ``Sail.BitVec.extractLsb 4 && x.getAppArgs[2]!.nat? == some 14 then
        let p := mkApp3 (mkConst ``decoded_funct3_bits) x.getAppArgs[1]! r d.toExpr
        let q ← mkAppM ``And.right #[p]
        proofs := proofs ++
          #[← mkAppM ``And.left #[p], ← mkAppM ``And.left #[q], ← mkAppM ``And.right #[q]]
    else if l.isAppOfArity ``Sail.BitVec.extractLsb 4 && l.getAppArgs[2]!.nat? == some 31
        && l.getAppArgs[3]!.nat? == some 20 then
      proofs := proofs.push d.toExpr
  for pr in proofs do
    let g ← getMainGoal
    let saved ← saveState
    try
      let r ← g.rewrite (← g.getType) pr
      replaceMainGoal ((← g.replaceTargetEq r.eNew r.eqProof) :: r.mvarIds)
    catch _ => saved.restore
  evalTactic (← `(tactic|
    first | exact Or.inl ⟨_, _, _, _, _, rfl⟩ | exact Or.inr rfl | exact rfl))

open Lean Meta Elab Tactic in
/-- Prove `∃ ast, ext_decode w s = .ok ast s ∧ Step.Matches i ast` for one instruction `i`.
The kernel checks the chain of equalities that `reduceDecoder` builds, one step per guard of
Sail's decoder. `matchDecodedFields` then proves
`Step.Matches i ast` for the decoded `ast`.
Cost: `prepareDecoderFields`, which makes O(n^2) comparisons for n hypotheses;
`decoderRunProofs`; one scan of the hypotheses with one `whnf` each; `decode32_start`; at most
400 steps, each one `whnf`, possibly one `isDefEq`, and one `reduceDecoder` call; then
`matchDecodedFields`. -/
elab "decode_matched" : tactic => do
  prepareDecoderFields
  withMainContext <| evalTactic (← `(tactic| refine ⟨?_, ?_, ?_⟩))
  let gs ← getGoals
  let (eqGoal, remaining) ← if (← whnf (← gs.head!.getType)).isConstOf ``instruction then
    gs.head!.setKind .natural
    pure (gs[1]!, gs.drop 2)
  else pure (gs.head!, gs.tail!)
  setGoals [eqGoal]
  let (w, s) ← withMainContext do
    let some (_, l, _) := (← whnf (← eqGoal.getType)).eq?
      | throwError "decoder equality expected"
    pure (l.getAppArgs[0]!, l.getAppArgs[1]!)
  let mut runs ← decoderRunProofs s
  let fields ← withMainContext do
    let mut fs := #[]
    for d in ← getLCtx do
      unless d.isImplementationDetail do
        if let some (_, _, _) := (← whnf d.type).eq? then
          fs := fs.push d.toExpr
    pure fs
  runs := runs ++ fields
  for name in [``Decode.landingPad_disabled, ``Decode.csr_enabled] do
    runs := runs.push (← mkCongrFun (mkConst name) s)
  evalTactic (← `(tactic| decode32_start))
  let g ← getMainGoal
  g.withContext do
    let some (_, left, right) := (← whnf (← g.getType)).eq? | throwError "equality expected"
    let ty ← inferType left
    let u ← getLevel ty
    let mut cursor := left
    let mut proof ← mkEqRefl left
    let mut done_ := false
    for _ in [:400] do
      unless done_ do
        let e ← whnf cursor
        if e.isAppOf ``EStateM.Result.ok then
          unless ← isDefEq e right do throwError "wrong decoded result"
          g.assign proof
          done_ := true
        else
          setGoals [g]
          let (next, pr) ← reduceDecoder cursor runs
          proof := mkApp6 (mkConst ``Eq.trans [u]) ty left cursor next proof pr
          cursor := next
    unless done_ do throwError "decoder reduction did not finish"
  setGoals remaining
  matchDecodedFields w

end Decode
