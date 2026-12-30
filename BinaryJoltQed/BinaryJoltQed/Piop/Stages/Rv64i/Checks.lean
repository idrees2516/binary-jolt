import BinaryJoltQed.Piop.Stages.Rv64i.Cert

/-!
# The verifier's checks of the plain RV64I PIOP as formulas

`eval_rv64i` states what the verifier of the block `rv64i` (`Rv64i/Cert.lean`) checks on a full
transcript, given by the challenges, rounds and messages of every stage: line by line, what each
stage draws, what it receives and what it checks, in the paper's notation, as ArkLib's
`eval_spartan` does for Spartan. A reader can check the block against the paper from this one
statement, without unfolding an input builder.

## Main statements

* `eval_rv64i`: the verifier's checks of the plain RV64I PIOP, stage by stage, as formulas.
* `eval_cycleReduction_plain`: the checks of `reduce.cycles` on the plain shape, where no member
  defers.

## Implementation notes

The proof nests one `eval_run_of` step per `run` line (`ScopeBlock.lean`), each fed with that
stage's `eval_` lemma, so no rewrite walks the checks of the earlier stages. The input builders
of the block are then unfolded by `dsimp`, and the remaining differences are definitional
(`congr`).
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt slice)
open BinaryJoltQed.Protocol.Tables (LaneRouter)
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Verifier.Stages.Memory.Bytecode (haltCheck)
open BinaryJoltQed.Verifier.Stages.Router.Cycles (Values)
open BinaryJoltQed.Verifier.Transcript (F128)

variable (admitted : Admitted) {O : OracleBundle} (view : TableView admitted O)
  (mirror : MirrorSet admitted.widths) (bitsOf : O.Data → BitTable admitted)
  (oracle : TraceOracle view)

/-- On the plain RV64I shape no member of `reduce.cycles` defers: the shape has no family. -/
theorem cycleDeferred_plainRv64iShape : cycleDeferred view (plainRv64iShape mirror) = none :=
  rfl

/-- **The checks of `reduce.cycles` on the plain RV64I shape**: no member defers, so the terminal
check is `v' = ∑_m β_m term_m(r₆, C)` and the output carries no family endpoint. -/
theorem eval_cycleReduction_plain (x : CycleInput view (plainRv64iShape mirror)) (d : O.Data)
    (θ : CycleCoefficients (plainRv64iShape mirror))
    (β : CycleBatchMember (plainRv64iShape mirror).familyCount.isSome → F128)
    (rounds : OracleTranscript (cycleBatch view (plainRv64iShape mirror)).roundsSpec)
    (C : Fin view.traceColumns → F128) :
    ((cycleReductionStage view (plainRv64iShape mirror)).script x).eval d
        (cycleTranscript view (plainRv64iShape mirror) θ β rounds C) =
      let B := cycleBatch view (plainRv64iShape mirror)
      let σ := ∑ m, β m * m.claim x θ
      let tr := B.decode σ rounds
      let r₆ := B.point tr
      (B.roundChecks σ tr ++
          [⟨"terminal", decide (B.finalValue σ tr = ∑ m, β m * m.term x θ r₆ C)⟩],
        ⟨r₆, C, none⟩, d) := by
  refine (eval_cycleReduction view (plainRv64iShape mirror) x d θ β rounds C).trans ?_
  dsimp only [cycleDeferred_plainRv64iShape, Option.map_none]
  simp only [ne_eq, not_true_eq_false, false_or, reduceCtorEq, ↓reduceIte]

/-- **The verifier's checks of the plain RV64I PIOP**, as formulas. On the transcript given by
each stage's challenges, rounds and messages, the verifier runs the eight stages in this order. In
each stage the round checks of its decoded rounds come first (they pass on every transcript,
`roundChecks_decodeRounds`), then:

1. `spartan.outer`
   (`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:185-186`): it draws `τ` and
   `β`, runs the rounds from the claim `0` to `r = (ρ₁, r₁)` and the value `v'`, receives `az`,
   `bz`, `cz` and checks `v' = β · eq(τ, r) · (az · bz + cz)`.
2. `router.slots`
   (`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:258-261`): it draws
   `c = (c_A, c_B)` and `β`, runs the rounds from `β (c_A az + c_B bz + cz + ϑ⁴ eq(ρ₁, 1))` to
   the slot point `x`, where `ϑ = X` is the fixed field element of the lane encoding
   (`Encoding.theta`), receives the five folds `f_ρ` and checks `v' = β ∑_ρ W_ρ(x) f_ρ`.
3. `router.cycles` (`crates/binary-jolt-verifier/src/verifier.rs:140-143`): it draws `β_ρ`, runs
   the rounds from `∑_ρ β_ρ f_ρ` to the cycle point `r₃`, receives the 18 values `v` and checks
   `v' = ∑_ρ β_ρ eq(r₁, r₃) Source_ρ Select_ρ`, written out per router.
4. `memory.read` (`crates/binary-jolt-verifier/src/verifier/memory/stream.rs:45`): it draws `τ`,
   `γ = (γ₀, γ₁, γ₂)`, `γ_p` and `β = (β_R, β_M, β_O)`, runs the rounds from
   `β_R (γ₀ rs1 + γ₁ rs2 + γ₂ rdPre) + β_M ramRead` to `(a_ram, r₄)`, receives the seven read
   values and checks, with `p = x_{0:6}` and `e = eq(r₃, r₄)`,
   `v' = β_R s_R e (γ₀ rs1Ra + γ₁ rs2Ra + γ₂ rdWa) registersVal + β_M e ramRa ramVal
   + β_O s_O eq(τ, a_ram) IoMask(a_ram) (ramFinal + ValIo(a_ram, p))`.
5. `memory.value` (`crates/binary-jolt-verifier/src/verifier/memory/stream.rs:80-86`): it draws
   `γ = (γ_v, γ_f)` and `β = (β_reg, β_ram)`, runs the rounds from
   `β_reg registersVal + β_ram (γ_v (ramVal + ι) + γ_f (ramFinal + ι))`, `ι = M̃₀(a_ram, p)`, to
   `r₅`, receives `rdWa`, `store`, `inc`, `ramRa` and checks, with `ℓ = lt(r₅, r₄)` and the
   protection weight `w_p`, `v' = β_reg (ℓ rdWa inc + ℓ rdWa store inc)
   + β_ram (γ_v ℓ ramRa store inc + γ_f ramRa store inc + γ_v w_p eq(r₄, r₅) store inc)`.
6. `memory.bytecode` (`crates/binary-jolt-verifier/src/verifier/memory/stream.rs:115-117` for the
   halt check and the draws, lines 210-216 for the rounds): it checks the public halt, draws
   `γ_t` for each bytecode term and `β`, runs the rounds from `β c_in` on the input `bc` to the
   address point `a_bc`, receives `z_bc` and checks
   `v' = β (z_bc + γ_κ eq(f, a_bc) ∑_y col_y(a_bc))`. Here `c_in = ∑_t γ_t c_t` combines the
   claimed values `c_t` of the bytecode terms (`inputClaim`), which `bc` collects from the
   fetched claims of `router.cycles`, the read values and the openings of `memory.value`.
7. `reduce.cycles` (`crates/binary-jolt-verifier/src/verifier/openings.rs:118-119`): it draws `θ`
   and `β_m`, runs the rounds from `∑_m β_m claim_m` on the record `cyc` to `r₆`, receives the
   column values `C` and checks `v' = ∑_m β_m term_m(r₆, C)`: no member defers on this shape.
   The members `m` are the bytecode read, the RAM address, the bits reduction and the chunk
   mirror; `claim_m` is the claim the member reduces (the address claim `z_bc`, the RAM address
   claims, the column claims and the mirror identities) and `term_m(r₆, C)` the value the
   verifier computes for it from `C` (`CycleBatchMember.claim`, `CycleBatchMember.term`).
8. `open.columns` (`crates/binary-jolt-verifier/src/verifier/openings.rs:134`): it checks that no
   family endpoint is present, which holds on this shape, draws `π` and the column point
   `ρ_col = (ρ_0, …, ρ_7)`, and checks against the oracle of the packed trace rows that the
   partials at `ρ_7` of the packed rows at `r₆ ‖ rev π` are those of the columns `C` folded with
   `π`. The columns `C` are indexed by the trace columns, and the fold reads them through the
   `2^{8+s}` cells of the sheet cube, of which there are exactly as many (`sheetCube_card`).

The PIOP outputs nothing and keeps the committed data `d`. -/
theorem eval_rv64i (x₀ : SpartanOuterInput) (d : O.Data)
    (τOuter : Fin (6 + admitted.logT) → F128) (βOuter : Unit → F128)
    (roundsOuter : OracleTranscript (outerBatch admitted bitsOf).roundsSpec)
    (sentOuter : SpartanOuterValues)
    (cSlots : Fin 2 → F128) (βSlots : Unit → F128)
    (roundsSlots : OracleTranscript (slotsBatch admitted bitsOf).roundsSpec)
    (folds : RouterSlotsFolds)
    (βCycles : LaneRouter → F128)
    (roundsCycles : OracleTranscript (routerCyclesBatch admitted bitsOf).roundsSpec) (v : Values)
    (τRead : Fin (admitted : MemoryView).logKRam → F128) (γRead : Fin 3 → F128) (γp : F128)
    (βRead : ReadMember → F128)
    (roundsRead : OracleTranscript (readBatch admitted bitsOf).roundsSpec) (sentRead : ReadValues)
    (γValue : Fin 2 → F128) (βValue : ValueMember → F128)
    (roundsValue : OracleTranscript (valueBatch admitted bitsOf).roundsSpec)
    (rdWa store inc ramRa : F128)
    (γBc : BytecodeTerm → F128) (βBc : Unit → F128)
    (roundsBc : OracleTranscript (bytecodeBatch admitted bitsOf).roundsSpec) (zBc : F128)
    (θ : CycleCoefficients (plainRv64iShape mirror))
    (βReduce : CycleBatchMember (plainRv64iShape mirror).familyCount.isSome → F128)
    (roundsReduce : OracleTranscript (cycleBatch view (plainRv64iShape mirror)).roundsSpec)
    (C : Fin view.traceColumns → F128)
    (π : Fin view.logTraceSheets → F128) (ρCol : Fin 8 → F128) :
    (rv64i admitted view mirror bitsOf oracle x₀).eval d
        (rv64iTranscript admitted view mirror bitsOf oracle
          (outerTranscript admitted bitsOf (τ := τOuter) (β := βOuter) (rounds := roundsOuter)
            (sent := sentOuter))
          (routerSlotsTranscript admitted bitsOf cSlots βSlots roundsSlots folds)
          (routerCyclesTranscript admitted bitsOf βCycles roundsCycles v)
          (readTranscript admitted bitsOf τRead γRead γp βRead roundsRead sentRead)
          (memoryValueTranscript admitted bitsOf γValue βValue roundsValue
            ⟨rdWa, store, inc, ramRa⟩)
          (bytecodeTranscript admitted bitsOf γBc βBc roundsBc zBc)
          (cycleTranscript view (plainRv64iShape mirror) θ βReduce roundsReduce C)
          (directOpeningTranscript view (plainRv64iShape mirror) oracle.bits π ρCol)) =
      let mem : MemoryView := admitted
      -- `spartan.outer`: rounds from the claim 0, then `az`, `bz`, `cz` at `r = (ρ₁, r₁)`
      let B_outer := outerBatch admitted bitsOf
      let tr_outer := B_outer.decode 0 roundsOuter
      let r := B_outer.point tr_outer
      let ρ₁ := fun i => r (Fin.castAdd admitted.logT i)
      let r₁ := fun i => r (Fin.natAdd 6 i)
      -- `router.slots`: rounds to the slot point `x`, then the five folds
      let B_slots := slotsBatch admitted bitsOf
      let claim_slots := βSlots () * (cSlots 0 * sentOuter.az + cSlots 1 * sentOuter.bz +
        sentOuter.cz + Encoding.theta ^ 4 * eq ρ₁ (bits (1 : Fin (2 ^ 6))))
      let tr_slots := B_slots.decode claim_slots roundsSlots
      let x := B_slots.point tr_slots
      -- `router.cycles`: rounds to the cycle point `r₃`, then the 18 values `v`
      let B_cycles := routerCyclesBatch admitted bitsOf
      let claim_cycles := βCycles .variant * folds.variant + βCycles .shift * folds.shift +
        βCycles .memory * folds.memory + βCycles .compare * folds.compare +
        βCycles .branch * folds.branch
      let tr_cycles := B_cycles.decode claim_cycles roundsCycles
      let r₃ := B_cycles.point tr_cycles
      let e₃ := eq r₁ r₃
      -- `memory.read`: rounds to `(a_ram, r₄)` at the bit point `p = x_{0:6}`
      let p := slice x 0 6
      let B_read := readBatch admitted bitsOf
      let claim_read := βRead .registers * (γRead 0 * v.rs1 + γRead 1 * v.rs2 +
        γRead 2 * v.rdPre) + βRead .ram * v.ramRead
      let tr_read := B_read.decode claim_read roundsRead
      let r_read := B_read.point tr_read
      let aRam : Fin mem.logKRam → F128 := fun i => r_read (Fin.castAdd mem.logT i)
      let r₄ := fun i => r_read (Fin.natAdd mem.logKRam i)
      let e₄ := eq r₃ r₄
      let s_R := ∏ j : Fin mem.logKRam with j.val < mem.logKRam - 5, (1 - aRam j)
      let s_O := ∏ i, (1 - r₄ i)
      -- `memory.value`: rounds to `r₅`
      let ι := mem.initialMemoryAt aRam p
      let claim_value := βValue .registers * sentRead.registersVal +
        βValue .ram * (γValue 0 * (sentRead.ramVal + ι) + γValue 1 * (sentRead.ramFinal + ι))
      let B_value := valueBatch admitted bitsOf
      let tr_value := B_value.decode claim_value roundsValue
      let r₅ := B_value.point tr_value
      let ℓ := lt r₅ r₄
      let w_p := mem.protectionWeightAt γp aRam
      -- `memory.bytecode`: the fetched claims of `v`, `rs1Ra`, `rs2Ra`, `rdWa` at `r₄` and
      -- `rdWa`, `store` at `r₅`; rounds to the address point `a_bc`
      let bc : BytecodeInput admitted :=
        { x := x, aRam := aRam, r₃ := r₃, r₄ := r₄, r₅ := r₅,
          claims :=
            { imm := v.imm, fallThroughPC := v.fallThroughPC, pcPlusImm := v.pcPlusImm,
              pc := v.pc, nextPC := v.nextPC, variant := v.variant, shiftKind := v.shiftKind,
              accessKind := v.accessKind, keyKind := v.keyKind, branch := v.branch,
              rs1Ra := sentRead.rs1Ra, rs2Ra := sentRead.rs2Ra, rdWaRead := sentRead.rdWa,
              rdWaWrite := rdWa, store := store } }
      let B_bc := bytecodeBatch admitted bitsOf
      let claim_bc := βBc () * inputClaim bc γBc
      let tr_bc := B_bc.decode claim_bc roundsBc
      let aBc := B_bc.point tr_bc
      let h := bytecodeFold bc γBc aBc
      -- `reduce.cycles`: rounds to `r₆`, then the column values `C`
      let cyc : CycleInput view (plainRv64iShape mirror) :=
        ⟨{ claims :=
              { addressClaim := zBc, ramRaRead := sentRead.ramRa, ramRaVal := ramRa,
                variantBits := v.variantBits, posRa0 := v.pos0, posRa1 := v.pos1,
                shouldBranch := v.shouldBranch, inc := inc },
            x := Vector.ofFn x, r₃ := Vector.ofFn r₃, r₄ := Vector.ofFn r₄,
            r₅ := Vector.ofFn r₅, aRam := Vector.ofFn aRam, aBc := Vector.ofFn aBc,
            folds := #v[h .router, h .read, h .value, h .entry, h .next] },
          -- the plain shape has no added column claim and no family: both lists are empty
          Fin.elim0, Fin.elim0⟩
      let B_reduce := cycleBatch view (plainRv64iShape mirror)
      let σ := ∑ m, βReduce m * m.claim cyc θ
      let tr_reduce := B_reduce.decode σ roundsReduce
      let r₆ := B_reduce.point tr_reduce
      -- `open.columns`: the columns `C` read on the `2^{8+s}` cells of the sheet cube
      let C_cube : Fin (2 ^ (8 + view.logTraceSheets)) → F128 :=
        fun j => C (Fin.cast (sheetCube_card view) j)
      ((B_outer.roundChecks 0 tr_outer ++
          [⟨"terminal", decide (B_outer.finalValue 0 tr_outer =
            βOuter () * (eq τOuter r * (sentOuter.az * sentOuter.bz + sentOuter.cz)))⟩]) ++
        ((B_slots.roundChecks claim_slots tr_slots ++
          [⟨"terminal", decide (B_slots.finalValue claim_slots tr_slots =
            βSlots () * ∑ ρ, slotWeight admitted ρ₁ cSlots x ρ * folds.get ρ)⟩]) ++
        ((B_cycles.roundChecks claim_cycles tr_cycles ++
          [⟨"terminal", decide (B_cycles.finalValue claim_cycles tr_cycles =
            βCycles .variant * (e₃ * routerSource x v .variant * v.variant) +
            βCycles .shift * (e₃ * v.rs2 * v.pos0 * v.pos1 * v.shiftKind) +
            βCycles .memory * (e₃ * routerSource x v .memory * v.pos0 * v.accessKind) +
            βCycles .compare * (e₃ * routerSource x v .compare * v.pos0 * v.pos1 * v.keyKind) +
            βCycles .branch * (e₃ * routerSource x v .branch * v.branch * v.shouldBranch))⟩]) ++
        ((B_read.roundChecks claim_read tr_read ++
          [⟨"terminal", decide (B_read.finalValue claim_read tr_read =
            βRead .registers * s_R * (e₄ * (γRead 0 * sentRead.rs1Ra + γRead 1 * sentRead.rs2Ra +
              γRead 2 * sentRead.rdWa) * sentRead.registersVal) +
            βRead .ram * (e₄ * sentRead.ramRa * sentRead.ramVal) +
            βRead .output * s_O * (eq τRead aRam *
              mleAt aRam (Tables.ioMask mem.widths mem.pub) * (sentRead.ramFinal +
                twoPartValue aRam p (Tables.valIo mem.widths mem.pub))))⟩]) ++
        ((B_value.roundChecks claim_value tr_value ++
          [⟨"terminal", decide (B_value.finalValue claim_value tr_value =
            βValue .registers * (ℓ * rdWa * inc + ℓ * rdWa * store * inc) +
            βValue .ram * (γValue 0 * ℓ * ramRa * store * inc + γValue 1 * ramRa * store * inc +
              γValue 0 * w_p * eq r₄ r₅ * store * inc))⟩]) ++
        ((⟨"public halt", haltCheck admitted⟩ :: (B_bc.roundChecks claim_bc tr_bc ++
          [⟨"terminal", decide (B_bc.finalValue claim_bc tr_bc =
            βBc () * (zBc + γBc .kappa * eqFinalAt aBc * variantColumnSum aBc))⟩])) ++
        ((B_reduce.roundChecks σ tr_reduce ++
          [⟨"terminal", decide (B_reduce.finalValue σ tr_reduce =
            ∑ m, βReduce m * m.term cyc θ r₆ C)⟩]) ++
        [⟨"no family endpoint", true⟩,
          ⟨"trace opening", decide (∀ i, columnPartials
            (foldedTrueColumns view (Fin.append r₆ (π ∘ Fin.rev)) d) (ρCol 7) i =
            columnPartials (foldColumns π C_cube) (ρCol 7) i)⟩])))))), (), d) := by
  have outer : ((spartanOuterStage admitted bitsOf).script x₀).eval d
      (outerTranscript admitted bitsOf (τ := τOuter) (β := βOuter) (rounds := roundsOuter)
        (sent := sentOuter)) = _ :=
    eval_spartanOuter admitted bitsOf (x := x₀) (d := d) (τ := τOuter) (β := βOuter)
      (rounds := roundsOuter) (sent := sentOuter)
  have slots (y) : ((routerSlotsDeferredStage admitted bitsOf).script y).eval d
      (routerSlotsTranscript admitted bitsOf cSlots βSlots roundsSlots folds) = _ :=
    eval_routerSlots (admitted := admitted) (bitsOf := bitsOf) (y := y) (d := d) (c := cSlots)
      (β := βSlots) (rounds := roundsSlots) (folds := folds)
  have cycles (c) : ((routerCyclesDeferredStage admitted bitsOf).script c).eval d
      (routerCyclesTranscript admitted bitsOf βCycles roundsCycles v) = _ :=
    eval_routerCycles (admitted := admitted) (bitsOf := bitsOf) (c := c) (d := d) (β := βCycles)
      (rounds := roundsCycles) (v := v)
  have read (y) : ((memoryReadStage admitted bitsOf).script y).eval d
      (readTranscript admitted bitsOf τRead γRead γp βRead roundsRead sentRead) = _ :=
    eval_memoryRead (mem := admitted) (bitsOf := bitsOf) (x := y) (d := d) (τ := τRead)
      (γ := γRead) (γp := γp) (β := βRead) (rounds := roundsRead) (sent := sentRead)
  have value (y) : ((memoryValueStage admitted bitsOf).script y).eval d
      (memoryValueTranscript admitted bitsOf γValue βValue roundsValue
        ⟨rdWa, store, inc, ramRa⟩) = _ :=
    eval_memoryValue (mem := admitted) (bitsOf := bitsOf) (x := y) (d := d) (γ := γValue)
      (β := βValue) (rounds := roundsValue) (rdWa := rdWa) (store := store) (inc := inc)
      (ramRa := ramRa)
  have bytecode (y) : ((memoryBytecodeStage admitted bitsOf).script y).eval d
      (bytecodeTranscript admitted bitsOf γBc βBc roundsBc zBc) = _ :=
    eval_memoryBytecode (admitted := admitted) (bitsOf := bitsOf) (x := y) (d := d) (γ := γBc)
      (β := βBc) (rounds := roundsBc) (z := zBc)
  have reduce (y) := eval_cycleReduction_plain admitted view mirror y d θ βReduce roundsReduce C
  have opening (y) : ((columnOpeningStage view (plainRv64iShape mirror) oracle).script y).eval d
      (directOpeningTranscript view (plainRv64iShape mirror) oracle.bits π ρCol) = _ :=
    eval_directOpening (view := view) (shape := plainRv64iShape mirror) (oracle := oracle.bits)
      (x := y) (d := d) (π := π) (ρ := ρCol)
  rw [rv64i_eq_bind]
  refine (eval_run_of outer (eval_run_of (slots _) (eval_run_of (cycles _)
    (eval_run_of (read _) (eval_run_of (value _) (eval_run_of (bytecode _)
      (eval_run_of (reduce _) (eval_output_of (opening _))))))))).trans ?_
  dsimp only [RouterSlotsOutput.cyclesInput, tailInputOf, readInputOf, valueInputOfRead,
    bytecodeInputOf, cycleInputOf, cycleRecordOf, sheetFoldStart, SheetFoldInput.start,
    Option.isNone_none]
  refine Prod.ext ?_ rfl
  congr

end BinaryJoltQed.Piop.Stages
