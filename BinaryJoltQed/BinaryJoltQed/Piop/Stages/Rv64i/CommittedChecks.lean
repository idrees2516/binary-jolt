import BinaryJoltQed.Piop.Stages.Rv64i.Checks
import BinaryJoltQed.Piop.Stages.Rv64i.CommittedCert

/-!
# The verifier's checks of the committed RV64I PIOP as formulas

`eval_rv64iCommitted` states what the verifier of the block `rv64iCommitted`
(`Rv64i/CommittedCert.lean`) checks on a full transcript, given by the challenges, rounds and
messages of every stage: line by line, what each stage draws, what it receives and what it
checks, in the paper's notation, as `eval_rv64i` (`Rv64i/Checks.lean`) does for the public mode
and ArkLib's `eval_spartan` does for Spartan. The first three stages and `memory.read`,
`reduce.cycles` and `open.columns` make the checks of the public mode; `memory.image`, committed
`memory.bytecode` and the two static openings are the checks that only the committed mode makes.

## Main statements

* `eval_rv64iCommitted`: the verifier's checks of the committed RV64I PIOP, stage by stage, as
  formulas.
* `eval_memoryReadImageValueStage_of`: the checks of the memory block `memory.read`,
  `memory.image`, `memory.value` when the checks of each of the three are written out.

## Implementation notes

The proof is that of `eval_rv64i`: one `eval_run_of` step per `run` line (`ScopeBlock.lean`),
each fed with that stage's `eval_` lemma, then `dsimp` on the input builders and `congr` for the
remaining definitional differences. The memory block is one `run` line; its checks come from
`eval_memoryReadImageValueStage_of`, stated over variables so that no rewrite walks the formulas.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt slice)
open BinaryJoltQed.Protocol.Tables (LaneRouter)
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Verifier.Stages.Router.Cycles (Values)
open BinaryJoltQed.Verifier.Transcript (F128)

/-- **The checks of the memory block when each stage's evaluation is written out**: if
`memory.read` evaluates to `(c₁, y, d)`, `memory.image` at its point to `(c₂, v, d)` and
`memory.value` at `ι = RamInitialInput(a_ram, p) + v` to `(c₃, z, d)`, the block evaluates to the
checks `c₁ ++ (c₂ ++ c₃)`, the three outputs and the data `d`. -/
theorem eval_memoryReadImageValueStage_of {admitted : Admitted} {O : OracleBundle}
    {bitsOf : O.Data → BitTable admitted}
    {staticOf : O.Data → StaticTable admitted.committedMeta.shape} {x : ReadInput admitted}
    {d : O.Data} {trRead : OracleTranscript (memoryReadStage admitted bitsOf).spec}
    {trImage : OracleTranscript (memoryImageBase admitted.committedMeta staticOf).spec}
    {trValue : OracleTranscript (memoryValueStageAt admitted bitsOf id).spec} {c₁ c₂ c₃}
    {y : ReadStageOutput admitted} {v : ImageOutput admitted.committedMeta}
    {z : ValueOutput admitted}
    (h₁ : ((memoryReadStage admitted bitsOf).script x).eval d trRead = (c₁, y, d))
    (h₂ : (memoryImage admitted.committedMeta staticOf (imageInputOfRead y.openings)).eval d
      trImage = (c₂, v, d))
    (h₃ : ((memoryValueStageAt admitted bitsOf id).script (valueViewOfImage y.openings v)).eval d
      trValue = (c₃, z, d)) :
    ((memoryReadImageValueStage admitted bitsOf staticOf).script x).eval d
        (memoryReadImageValueTranscript admitted bitsOf staticOf trRead trImage trValue) =
      (c₁ ++ (c₂ ++ c₃), ⟨y, v, z⟩, d) := by
  refine (eval_memoryReadImageValue admitted bitsOf staticOf x d trRead trImage trValue).trans ?_
  rw [memoryRead_eq_script]
  dsimp only
  rw [h₁]
  dsimp only
  rw [h₂]
  dsimp only
  rw [h₃, List.append_assoc]

variable (admitted : Admitted) {O : OracleBundle} (view : TableView admitted O)
  (mirror : MirrorSet admitted.widths) (bitsOf : O.Data → BitTable admitted)
  (staticOf : O.Data → StaticTable admitted.committedMeta.shape) (traceOracle : TraceOracle view)
  (staticOracle : StaticFaceOracle staticOf)

/-- **The verifier's checks of the committed RV64I PIOP**, as formulas. On the transcript given
by each stage's challenges, rounds and messages, the verifier runs the stages in this order. In
each stage the round checks of its decoded rounds come first (they pass on every transcript,
`roundChecks_decodeRounds`), then:

1. to 4. `spartan.outer`, `router.slots`, `router.cycles` and `memory.read` check what they check
   in the public mode (`eval_rv64i`): the terminal checks
   `v' = β · eq(τ, r) · (az · bz + cz)`, `v' = β ∑_ρ W_ρ(x) f_ρ`,
   `v' = ∑_ρ β_ρ eq(r₁, r₃) Source_ρ Select_ρ` and the memory read equation.
5. `memory.image` (`crates/binary-jolt-verifier/src/verifier/memory/stream.rs:55-60`): at the
   point `(a_ram, p)` of `memory.read`, it receives `v = RamInitialImage`, draws `β`, runs the
   rounds from `β v` to `u`, receives the 256 columns `c_img` of the image face at the row point
   `u_row` and checks `v' = β · ImageTerm(a_ram, p, u, c_img)`; it then draws `ρ_img`.
6. `memory.value` checks the equation of the public mode at
   `ι = RamInitialInput(a_ram, p) + v` in place of `M̃₀(a_ram, p)`.
7. committed `memory.bytecode` makes no halt check. It draws `γ_t` and `β`, runs the rounds from
   `β c_in`, `c_in = ∑_t γ_t c_t` over the claimed values of the bytecode terms (`inputClaim`), to
   `a_bc`, receives `z_bc` and the 256 static bytecode columns `c_bc` at `a_bc` and checks
   `v' = β (z_bc + γ_κ eq(f, a_bc) H(c_bc))`, with `f` the final row of the committed metadata and
   `H(c_bc)` the halt term of `c_bc`; it then draws `ρ_bc` and computes the folds `h_e` from
   `c_bc` (`foldsFromColumnsMeta`).
8. `reduce.cycles` checks `v' = ∑_m β_m term_m(r₆, C)` as in the public mode, with the bytecode
   read weighed by these folds `h_e`.
9. `open.columns` checks that no family endpoint is present and the trace opening, as in the
   public mode.
10. The static openings draw nothing. They check, for the bytecode face at `a_bc` and then the
   image face at `u_row`, that the 128 partials of the static face at the last column coordinate
   (`ρ_bc 7`, `ρ_img 7`) are those of the sent columns. Rust opens these two face claims in the
   WHIR call that opens the trace claim
   (`crates/binary-jolt-verifier/src/verifier/openings.rs:263-270`).

The PIOP outputs nothing and keeps the committed data `d`. -/
theorem eval_rv64iCommitted (x₀ : SpartanOuterInput) (d : O.Data)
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
    (vImage : F128) (βImage : Unit → F128)
    (roundsImage : OracleTranscript (imageBatch admitted.committedMeta staticOf).roundsSpec)
    (cImage : Fin 256 → F128) (ρImage : Fin 8 → F128)
    (γValue : Fin 2 → F128) (βValue : ValueMember → F128)
    (roundsValue : OracleTranscript (valueBatchAt admitted bitsOf id).roundsSpec)
    (rdWa store inc ramRa : F128)
    (γBc : BytecodeTerm → F128) (βBc : Unit → F128)
    (roundsBc : OracleTranscript (bytecodeCommittedBatch admitted bitsOf staticOf).roundsSpec)
    (zBc : F128) (cBc : Fin 256 → F128) (ρBc : Fin 8 → F128)
    (θ : CycleCoefficients (plainRv64iShape mirror))
    (βReduce : CycleBatchMember (plainRv64iShape mirror).familyCount.isSome → F128)
    (roundsReduce : OracleTranscript (cycleBatch view (plainRv64iShape mirror)).roundsSpec)
    (C : Fin view.traceColumns → F128)
    (π : Fin view.logTraceSheets → F128) (ρCol : Fin 8 → F128) :
    (rv64iCommitted admitted view mirror bitsOf staticOf traceOracle staticOracle x₀).eval d
        (rv64iCommittedTranscript admitted view mirror bitsOf staticOf traceOracle staticOracle
          (outerTranscript admitted bitsOf (τ := τOuter) (β := βOuter) (rounds := roundsOuter)
            (sent := sentOuter))
          (routerSlotsTranscript admitted bitsOf cSlots βSlots roundsSlots folds)
          (routerCyclesTranscript admitted bitsOf βCycles roundsCycles v)
          (readTranscript admitted bitsOf τRead γRead γp βRead roundsRead sentRead)
          (memoryImageTranscript admitted.committedMeta staticOf vImage βImage roundsImage cImage
            ρImage)
          (memoryValueTranscriptAt admitted bitsOf id γValue βValue roundsValue
            ⟨rdWa, store, inc, ramRa⟩)
          (bytecodeCommittedTranscript admitted bitsOf staticOf γBc βBc roundsBc zBc cBc ρBc)
          (cycleTranscript view (plainRv64iShape mirror) θ βReduce roundsReduce C)
          (directOpeningTranscript view (plainRv64iShape mirror) traceOracle.bits π ρCol)
          (Generic.Transcript.append _ (fun _ => _) ⟨⟩
            (Generic.Transcript.append _ (fun _ => _) ⟨⟩ ⟨⟩))) =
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
      -- `memory.image`: at `(a_ram, p)`, rounds from `β v` to `u`, then the image columns
      let B_image := imageBatch admitted.committedMeta staticOf
      let claim_image := βImage () * vImage
      let tr_image := B_image.decode claim_image roundsImage
      let u := B_image.point tr_image
      -- `memory.value`: at `ι = RamInitialInput(a_ram, p) + v`, rounds to `r₅`
      let ι := inputMemoryAtMeta admitted.committedMeta aRam p + vImage
      let claim_value := βValue .registers * sentRead.registersVal +
        βValue .ram * (γValue 0 * (sentRead.ramVal + ι) + γValue 1 * (sentRead.ramFinal + ι))
      let B_value := valueBatchAt admitted bitsOf id
      let tr_value := B_value.decode claim_value roundsValue
      let r₅ := B_value.point tr_value
      let ℓ := lt r₅ r₄
      let w_p := mem.protectionWeightAt γp aRam
      -- committed `memory.bytecode`: the same input as in the public mode; rounds to `a_bc`,
      -- then `z_bc` and the static bytecode columns `c_bc`
      let bc : BytecodeInput admitted :=
        { x := x, aRam := aRam, r₃ := r₃, r₄ := r₄, r₅ := r₅,
          claims :=
            { imm := v.imm, fallThroughPC := v.fallThroughPC, pcPlusImm := v.pcPlusImm,
              pc := v.pc, nextPC := v.nextPC, variant := v.variant, shiftKind := v.shiftKind,
              accessKind := v.accessKind, keyKind := v.keyKind, branch := v.branch,
              rs1Ra := sentRead.rs1Ra, rs2Ra := sentRead.rs2Ra, rdWaRead := sentRead.rdWa,
              rdWaWrite := rdWa, store := store } }
      let B_bc := bytecodeCommittedBatch admitted bitsOf staticOf
      let claim_bc := βBc () * inputClaim bc γBc
      let tr_bc := B_bc.decode claim_bc roundsBc
      let aBc := B_bc.point tr_bc
      let h := foldsFromColumnsMeta admitted.committedMeta x aRam γBc aBc cBc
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
        (((B_read.roundChecks claim_read tr_read ++
          [⟨"terminal", decide (B_read.finalValue claim_read tr_read =
            βRead .registers * s_R * (e₄ * (γRead 0 * sentRead.rs1Ra + γRead 1 * sentRead.rs2Ra +
              γRead 2 * sentRead.rdWa) * sentRead.registersVal) +
            βRead .ram * (e₄ * sentRead.ramRa * sentRead.ramVal) +
            βRead .output * s_O * (eq τRead aRam *
              mleAt aRam (Tables.ioMask mem.widths mem.pub) * (sentRead.ramFinal +
                twoPartValue aRam p (Tables.valIo mem.widths mem.pub))))⟩]) ++
        ((B_image.roundChecks claim_image tr_image ++
          [⟨"terminal", decide (B_image.finalValue claim_image tr_image =
            βImage () * imageTerm admitted.committedMeta ⟨aRam, p⟩ u cImage)⟩]) ++
        (B_value.roundChecks claim_value tr_value ++
          [⟨"terminal", decide (B_value.finalValue claim_value tr_value =
            βValue .registers * (ℓ * rdWa * inc + ℓ * rdWa * store * inc) +
            βValue .ram * (γValue 0 * ℓ * ramRa * store * inc + γValue 1 * ramRa * store * inc +
              γValue 0 * w_p * eq r₄ r₅ * store * inc))⟩]))) ++
        ((B_bc.roundChecks claim_bc tr_bc ++
          [⟨"terminal", decide (B_bc.finalValue claim_bc tr_bc =
            βBc () * (zBc + γBc .kappa * eqFinalMeta admitted.committedMeta aBc *
              committedHaltTerm admitted.committedMeta.panic cBc))⟩]) ++
        ((B_reduce.roundChecks σ tr_reduce ++
          [⟨"terminal", decide (B_reduce.finalValue σ tr_reduce =
            ∑ m, βReduce m * m.term cyc θ r₆ C)⟩]) ++
        ([⟨"no family endpoint", true⟩,
          ⟨"trace opening", decide (∀ i, columnPartials
            (foldedTrueColumns view (Fin.append r₆ (π ∘ Fin.rev)) d) (ρCol 7) i =
            columnPartials (foldColumns π C_cube) (ρCol 7) i)⟩] ++
        [⟨"static opening", decide (∀ i, columnPartials
            (staticFaceColumns (staticOf d) .bytecode aBc) (ρBc 7) i =
            columnPartials cBc (ρBc 7) i)⟩,
          ⟨"static opening", decide (∀ i, columnPartials
            (staticFaceColumns (staticOf d) .image (imageRowPoint u)) (ρImage 7) i =
            columnPartials cImage (ρImage 7) i)⟩])))))), (), d) := by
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
  have block (y) : ((memoryReadImageValueStage admitted bitsOf staticOf).script y).eval d
      (memoryReadImageValueTranscript admitted bitsOf staticOf
        (readTranscript admitted bitsOf τRead γRead γp βRead roundsRead sentRead)
        (memoryImageTranscript admitted.committedMeta staticOf vImage βImage roundsImage cImage
          ρImage)
        (memoryValueTranscriptAt admitted bitsOf id γValue βValue roundsValue
          ⟨rdWa, store, inc, ramRa⟩)) = _ :=
    eval_memoryReadImageValueStage_of
      (eval_memoryRead (mem := admitted) (bitsOf := bitsOf) (x := y) (d := d) (τ := τRead)
        (γ := γRead) (γp := γp) (β := βRead) (rounds := roundsRead) (sent := sentRead))
      (eval_memoryImage (cm := admitted.committedMeta) (staticOf := staticOf) (x := _) (d := d)
        (v := vImage) (β := βImage) (rounds := roundsImage) (cols := cImage) (ρ := ρImage))
      (eval_memoryValueAt (mem := admitted) (bitsOf := bitsOf) (view := id) (z := _) (d := d)
        (γ := γValue) (β := βValue) (rounds := roundsValue) (rdWa := rdWa) (store := store)
        (inc := inc) (ramRa := ramRa))
  have bytecode (y) : ((memoryBytecodeCommittedStage admitted bitsOf staticOf).script y).eval d
      (bytecodeCommittedTranscript admitted bitsOf staticOf γBc βBc roundsBc zBc cBc ρBc) = _ :=
    eval_memoryBytecodeCommitted (admitted := admitted) (bitsOf := bitsOf) (staticOf := staticOf)
      (x := y) (d := d) (γ := γBc) (β := βBc) (rounds := roundsBc) (z := zBc) (c := cBc)
      (ρ := ρBc)
  have reduce (y) := eval_cycleReduction_plain admitted view mirror y d θ βReduce roundsReduce C
  have opening (y) :
      ((columnOpeningStage view (plainRv64iShape mirror) traceOracle).script y).eval d
        (directOpeningTranscript view (plainRv64iShape mirror) traceOracle.bits π ρCol) = _ :=
    eval_directOpening (view := view) (shape := plainRv64iShape mirror)
      (oracle := traceOracle.bits) (x := y) (d := d) (π := π) (ρ := ρCol)
  have statics (y) := eval_staticOpenings (staticOracle := staticOracle) y d
  rw [rv64iCommitted_eq_bind]
  refine (eval_run_of outer (eval_run_of (slots _) (eval_run_of (cycles _)
    (eval_run_of (block _) (eval_run_of (bytecode _) (eval_run_of (reduce _)
      (eval_run_of (opening _) (eval_output_of (statics _))))))))).trans ?_
  dsimp only [RouterSlotsOutput.cyclesInput, tailInputOf, readInputOf, imageInputOfRead,
    valueViewOfImage, valueInputOfRead, bytecodeInputOf, committedCycleInputOf,
    committedCycleRecordOf, bytecodeColumnOutput, staticFaceClaimOf, sheetFoldStart,
    SheetFoldInput.start, Option.isNone_none]
  refine Prod.ext ?_ rfl
  congr

end BinaryJoltQed.Piop.Stages
