import BinaryJoltQed.Piop.Stages.Beside
import BinaryJoltQed.Piop.Stages.Router.SlotsCert
import BinaryJoltQed.Piop.Stages.Router.Slots.DeferredDefs
import BinaryJoltQed.Piop.Stages.Spartan.OuterCert

/-!
# `router.slots` with the claims it binds at its slot point

Four claims about the committed witness reach the verifier only through tables read at
coordinates of the slot point `x` that `router.slots` draws (`Router/Slots/DeferredDefs.lean`):

* `EntryPc` at the bit point `p = x_{0:6}`: `lift(entry, p) = PC(p, 0)` (`EntryAt`);
* `OutputsAgree` at `p`: `IoMask(k) (RamFinal(k, p) + ValIo(k, p)) = 0` for every RAM word `k`
  (`OutputsAt`);
* `ProtectedStoresKeep` at `p`: the protected-write residual `P(p, j)` is zero for every cycle `j`
  (`ProtectedAtSlot`);
* the one-hot claim of `Pos₀` and `Pos₁` at the digit points `x_{6:9}` and `x_{9:12}`: the mirror
  residual of each position chunk is zero there at every cycle (`PosMirrorAtSlot`).
  `router.cycles` binds the cycle variables of the last two claims at its cycle point `r₃`
  (`Router/Cycles/Deferred.lean`).

These are the *deferred slot claims*: Rust tests none of them in `router.slots`, the stage binds
each at its point `x`, no later stage of the front chain checks it, and so the input claims of the
chain must carry it.

A later stage that reads such a table at `x` learns only that it vanishes at `x`, which a nonzero
table can do. The claim that the table is zero is bound while `x` is drawn: the extension of each
table in the slot variables is a side family of the slot batch (`Batch.Side`), and the stage
`slotsBatch.stageWithSide` turns the claim that every side polynomial is zero into the claim that
every side polynomial vanishes at `x`. The extensions of the word-bit tables are multilinear and
the mirror residuals have degree at most two in each digit, so every side polynomial has degree
at most two in each round, the degree of the slot batch: the side families add no error
(`Batch.stageWithSide_cert`).

The stage `routerSlotsDeferredStage` is `router.slots` under the four claims. It runs the script
of `routerSlotsStage` (`routerSlotsDeferredStage_script`), which the block `routerSlots` writes as
(`routerSlots_eq_script`):

```
protocol
  input y
  run drawn ← fun _ => (slotsDraw admitted bitsOf).script y
  run z, oracles o ← fun _ => (slotsBatch admitted bitsOf).stage.script drawn
  output z, oracles o
```

* The first `run` draws the lane coefficients `c = (c_A, c_B)`.
* The second `run` is the slot batch. The verifier draws `β`, the 17 rounds of degree two reduce
  `β · (c_A · az + c_B · bz + cz + θ⁴ eq(ρ₁, 1))` to the value `v'` at the slot point `x`, the
  prover sends the five folds `f_ρ`, and the verifier checks `v' = β ∑_ρ W_ρ(x) · f_ρ`
  (`eval_routerSlots`).

The side families add no line to the script. They change only the claims. The input claims are
those of `router.slots` and the four claims about the witness (`DeferredSlotInvariants`). The
output claims are `f_ρ = Fold_ρ(x)` for each router and the four claims read at `x`. The error is
that of `router.slots`, `36 / |F|`.

## Main definitions

* `entrySide`, `outputSide`, `protectedSlotSide`, `posMirrorSlotSide`: the four side families.
* `slotsDeferredSide`: the four as one side family (`Batch.Side.prod`).
* `routerSlotsDeferredStage`: `router.slots` with the four side families.
* `outerThenSlotsDeferred`: `spartan.outer`, then `routerSlotsDeferredStage`, under the four
  claims.

## Main statements

* `entrySide_zero_iff`, `outputSide_zero_iff`, `protectedSlotSide_zero_iff`,
  `posMirrorSlotSide_zero_iff`, `slotsDeferredSide_zero_iff`: the side polynomials are zero
  exactly when the claims hold.
* `routerSlotsDeferredStage_script`, `routerSlotsDeferredStage_errBound`: the script and the error
  of `router.slots`.
* `routerSlotsDeferredStage_pre`, `routerSlotsDeferredStage_post`: the input and output claims.
* `routerSlotsDeferredStage_cert`, `outerThenSlotsDeferred_cert`: the certificates.

## Implementation notes

Rust tests none of the four claims in `router.slots`. It passes `x` on, and the later stages read
the tables at it: `memory.read` takes `p = x_{0:6}` from `router.slots`
(`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::upstream_batch`, lines 308-313),
runs the output check `RamOutputCheck` at `p` with target zero (lines 345-362, the draw of `τ` and
`MemoryReadBatchSumchecks::new_with_output`;
`crates/binary-jolt-verifier/src/stages/memory/read/ram_output_check.rs::RamOutputCheck`,
lines 35-91), and folds the protected writes into the RAM read claim with the coefficient
`γ_p`, with no claim of their own
(`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::RamProtection::draw`,
lines 158-216). `memory.bytecode` reads
the bit point from `router_slots.x`
(`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs:170`) and forms the
claim `lift(entry, p)` of its entry term
(`crates/binary-jolt-verifier/src/stages/memory/bytecode/bytecode_read.rs:66`,
in `BytecodeReadAddress::new`). `reduce.cycles` reads the digit points of `Pos₀` and `Pos₁`
as slices of `x`
(`crates/binary-jolt-verifier/src/stages/reduce/cycles/chunk_mirror.rs::ChunkMirror::new_shared`,
lines 74-77). In each case the claim tested is the table at the point `x`, whose coordinates are
the challenges of the slot batch; the soundness argument that a nonzero table rarely vanishes at
`x` is an argument about those challenges, which the Lean model makes in the stage that draws them.
The side families add no message and no check: the verifier is the verifier of `router.slots`.

## References

* `sections/04_piop.tex` of the paper, subsection "Routers" (`sec:piop-routers`), paragraph
  "The slot-routing sum-check" (`eq:piop-2a`), and the entry term of the bytecode read
  (`eq:piop-next`).
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive Interaction OracleComp
open MvPolynomial
open BinaryJoltQed.Protocol
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Verifier.Transcript (F128)
open scoped ENNReal

variable (admitted : Admitted) {O : OracleBundle} (bitsOf : O.Data → BitTable admitted)

/-! ## The side families -/

/-- **The side family of `EntryPc`**: the extension of `entry_i + PC[i, 0]` in the bit slots. On
the batch's output it says `lift(entry, p) = PC(p, 0)` at `p = x_{0:6}`. -/
def entrySide : (slotsBatch admitted bitsOf).Side Unit where
  poly _ d _ := bitSlotPoly (entrySlotTable admitted (bitsOf d))
  degree_le _ _ _ j := (degreeOf_bitSlotPoly_le _ j).trans one_le_two
  post y d := EntryAt admitted y.x (bitsOf d)
  post_iff _ d r _ _ _ :=
    (entryAt_iff_eval admitted r (bitsOf d)).trans ⟨fun h _ => h, fun h => h ()⟩

/-- **The side family of `OutputsAgree`**: for each RAM word `k`, the extension of
`IoMask[k] (RamFinal[k, i] + ValIo[k, i])` in the bit slots. On the batch's output it says
`IoMask(k) (RamFinal(k, p) + ValIo(k, p)) = 0` at `p = x_{0:6}` for every `k`. -/
def outputSide : (slotsBatch admitted bitsOf).Side (Fin (2 ^ admitted.logKRam)) where
  poly _ d k := bitSlotPoly (outputSlotTable admitted (bitsOf d) k)
  degree_le _ _ _ j := (degreeOf_bitSlotPoly_le _ j).trans one_le_two
  post y d := OutputsAt admitted y.x (bitsOf d)
  post_iff _ d r _ _ _ := outputsAt_iff_eval admitted r (bitsOf d)

/-- **The side family of `ProtectedStoresKeep`**: for each cycle `j`, the extension of the
protected-write residual `P[i, j]` in the bit slots. On the batch's output it says
`P(p, j) = 0` at `p = x_{0:6}` for every `j`. -/
def protectedSlotSide : (slotsBatch admitted bitsOf).Side (Fin (2 ^ admitted.logT)) where
  poly _ d j := bitSlotPoly fun i => protectedResidual (bitsOf d) i j
  degree_le _ _ _ j := (degreeOf_bitSlotPoly_le _ j).trans one_le_two
  post y d := ProtectedAtSlot admitted y.x (bitsOf d)
  post_iff _ d r _ _ _ := protectedAtSlot_iff_eval admitted r (bitsOf d)

/-- **The side family of the one-hot claim of the position chunks**: for each chunk `Pos_δ` and
cycle `j`, the mirror residual of the digit vector in the digit slots `6 + 3δ` to `8 + 3δ`. On
the batch's output it says that every such residual vanishes at `x_{6+3δ : 9+3δ}`. -/
def posMirrorSlotSide : (slotsBatch admitted bitsOf).Side (Fin 2 × Fin (2 ^ admitted.logT)) where
  poly _ d i := posMirrorPoly admitted (bitsOf d) i.1 i.2
  degree_le _ _ i j := degreeOf_posMirrorPoly_le admitted _ i.1 i.2 j
  post y d := PosMirrorAtSlot admitted y.x (bitsOf d)
  post_iff _ d r _ _ _ := posMirrorAtSlot_iff_eval admitted r (bitsOf d)

/-- **The four side families as one**, in the order entry, outputs, protected writes, position
chunks. -/
def slotsDeferredSide :
    (slotsBatch admitted bitsOf).Side
      (Unit ⊕ Fin (2 ^ admitted.logKRam) ⊕ Fin (2 ^ admitted.logT) ⊕
        Fin 2 × Fin (2 ^ admitted.logT)) :=
  (entrySide admitted bitsOf).prod ((outputSide admitted bitsOf).prod
    ((protectedSlotSide admitted bitsOf).prod (posMirrorSlotSide admitted bitsOf)))

variable {admitted bitsOf}

/-- The side polynomial of `EntryPc` is zero exactly when `EntryPc` holds. -/
theorem entrySide_zero_iff (z : WithValue (SpartanOuterOutput admitted) (Fin 2 → F128))
    (d : O.Data) :
    (∀ i, (entrySide admitted bitsOf).poly z d i = 0) ↔
      EntryPc admitted.widths (fieldTable (bitsOf d)) admitted.pub :=
  ⟨fun h => (entryPc_iff admitted _).mpr ((bitSlotPoly_eq_zero_iff _).mp (h ())),
    fun h _ => (bitSlotPoly_eq_zero_iff _).mpr ((entryPc_iff admitted _).mp h)⟩

/-- The side polynomials of `OutputsAgree` are zero exactly when `OutputsAgree` holds. -/
theorem outputSide_zero_iff (z : WithValue (SpartanOuterOutput admitted) (Fin 2 → F128))
    (d : O.Data) :
    (∀ k, (outputSide admitted bitsOf).poly z d k = 0) ↔
      Protocol.OutputsAgree admitted.widths (fieldTable (bitsOf d)) admitted.pub :=
  forall_congr' fun _ => bitSlotPoly_eq_zero_iff _

/-- The side polynomials of `ProtectedStoresKeep` are zero exactly when `ProtectedStoresKeep`
holds. -/
theorem protectedSlotSide_zero_iff (z : WithValue (SpartanOuterOutput admitted) (Fin 2 → F128))
    (d : O.Data) :
    (∀ j, (protectedSlotSide admitted bitsOf).poly z d j = 0) ↔
      ProtectedStoresKeep admitted.widths (fieldTable (bitsOf d)) admitted.pub
        admitted.protectedWords :=
  (forall_congr' fun _ => bitSlotPoly_eq_zero_iff _).trans forall_comm

/-- The side polynomials of the position chunks are zero exactly when both chunks are one-hot at
every cycle. -/
theorem posMirrorSlotSide_zero_iff (z : WithValue (SpartanOuterOutput admitted) (Fin 2 → F128))
    (d : O.Data) :
    (∀ i, (posMirrorSlotSide admitted bitsOf).poly z d i = 0) ↔
      PosChunksOneHot admitted (bitsOf d) :=
  Prod.forall.trans (forall₂_congr fun δ j => posMirrorPoly_eq_zero_iff admitted _ δ j)

/-- **The side polynomials of `router.slots` are zero exactly when the four claims hold**
(`DeferredSlotInvariants`). -/
theorem slotsDeferredSide_zero_iff (z : WithValue (SpartanOuterOutput admitted) (Fin 2 → F128))
    (d : O.Data) :
    (∀ i, (slotsDeferredSide admitted bitsOf).poly z d i = 0) ↔
      DeferredSlotInvariants admitted (bitsOf d) :=
  (Batch.Side.prod_zero_iff _ _ z d).trans <| and_congr (entrySide_zero_iff z d) <|
    (Batch.Side.prod_zero_iff _ _ z d).trans <| and_congr (outputSide_zero_iff z d) <|
      (Batch.Side.prod_zero_iff _ _ z d).trans <|
        and_congr (protectedSlotSide_zero_iff z d) (posMirrorSlotSide_zero_iff z d)

variable (admitted bitsOf)

/-! ## The stage -/

/-- **`router.slots` under the four claims that it binds at the slot point `x`**, from the claims
of `spartan.outer` (`az`, `bz`, `cz` are `A`, `B′`, `C″` at `(ρ₁, r₁)`) and the four claims about
the witness (`DeferredSlotInvariants`) to the fold claims `f_ρ = Fold_ρ(x)` and the four claims
read at `x` (`EntryAt`, `OutputsAt`, `ProtectedAtSlot`, `PosMirrorAtSlot`).

1. The verifier draws `c = (c_A, c_B)` (`slotsDraw`).
2. The verifier draws `β`, and the 17 rounds of degree two reduce
   `β · (c_A · az + c_B · bz + cz + θ⁴ eq(ρ₁, 1))` to `v'` at `x`.
3. The prover sends the five folds `f_ρ`.
4. The verifier checks `v' = β ∑_ρ W_ρ(x) · f_ρ`.

These are the messages and checks of `routerSlotsStage`. The slot batch carries the four side
families (`slotsDeferredSide`), which add no message and no check. -/
def routerSlotsDeferredStage :
    Stage O (SpartanOuterOutput admitted) (RouterSlotsOutput admitted) :=
  ((slotsDraw admitted bitsOf).seq
      ((slotsBatch admitted bitsOf).stageWithSide (slotsDeferredSide admitted bitsOf)) id).assuming
    fun d => DeferredSlotInvariants admitted (bitsOf d)

/-- **The side families change nothing the verifier does**: the stage runs the script of
`router.slots`. -/
theorem routerSlotsDeferredStage_script :
    (routerSlotsDeferredStage admitted bitsOf).script = (routerSlotsStage admitted bitsOf).script :=
  rfl

/-- **The error is that of `router.slots`**, `36 / |F|`: the side families have degree at most
two in each round, the degree of the slot batch. -/
theorem routerSlotsDeferredStage_errBound :
    (routerSlotsDeferredStage admitted bitsOf).errBound = (36 : ℝ≥0∞) / Fintype.card F128 :=
  routerSlotsStage_errBound admitted bitsOf

/-- **The input claims**: those of `router.slots` (`az`, `bz`, `cz` are `A`, `B′`, `C″` at
`(ρ₁, r₁)`) and the four claims about the witness. -/
theorem routerSlotsDeferredStage_pre (y : SpartanOuterOutput admitted) (d : O.Data) :
    (routerSlotsDeferredStage admitted bitsOf).Pre y d ↔
      y.values = outerTrueValues (bitsOf d) y.ρ₁ y.r₁ ∧
        DeferredSlotInvariants admitted (bitsOf d) :=
  Iff.rfl

/-- **The output claims**: each sent fold is `Fold_ρ(x)`, and the four claims hold at `x`:
`lift(entry, p) = PC(p, 0)`, `IoMask(k) (RamFinal(k, p) + ValIo(k, p)) = 0` for every RAM word
`k`, `P(p, j) = 0` for every cycle `j`, at `p = x_{0:6}`, and the mirror residuals of `Pos₀`,
`Pos₁` vanish at `x_{6:9}`, `x_{9:12}`. -/
theorem routerSlotsDeferredStage_post (z : RouterSlotsOutput admitted) (d : O.Data) :
    (routerSlotsDeferredStage admitted bitsOf).Post z d ↔
      z.folds = slotTrueFolds admitted (bitsOf d) z.r₁ z.x ∧ EntryAt admitted z.x (bitsOf d) ∧
        OutputsAt admitted z.x (bitsOf d) ∧ ProtectedAtSlot admitted z.x (bitsOf d) ∧
        PosMirrorAtSlot admitted z.x (bitsOf d) :=
  Iff.rfl

/-- **`router.slots` under the four claims is certified**, with the error `36 / |F|`. The draw of
`c` does not touch the claims about the witness, so they pass to the slot batch beside its
Sum-check claim (`Stage.Cert.seq_assuming`); there the claims are that the side polynomials are
zero (`slotsDeferredSide_zero_iff`), and the batch is certified with its side families at its
own errors (`Batch.stageWithSide_cert`). -/
theorem routerSlotsDeferredStage_cert : (routerSlotsDeferredStage admitted bitsOf).Cert :=
  Stage.Cert.seq_assuming (input := id) (slotsDraw_cert admitted bitsOf)
    ((slotsBatch admitted bitsOf).stageWithSide_cert (slotsBatch_memberFacts admitted bitsOf) _)
    (fun z d claim inv => ⟨claim, (slotsDeferredSide_zero_iff z d).mpr inv⟩)
    fun z d pre => ⟨pre.1, (slotsDeferredSide_zero_iff z d).mp pre.2⟩

/-- **`spartan.outer`, then `router.slots` under the four claims**, with the four claims about
the witness added to the input claims of `spartan.outer`. -/
def outerThenSlotsDeferred : Stage O SpartanOuterInput (RouterSlotsOutput admitted) :=
  ((spartanOuterStage admitted bitsOf).seq (routerSlotsDeferredStage admitted bitsOf) id).assuming
    fun d => DeferredSlotInvariants admitted (bitsOf d)

/-- **`spartan.outer`, then `router.slots` under the four claims, is certified.** The output
claims of `spartan.outer` and the four claims are the input claims of
`routerSlotsDeferredStage` (`Stage.Cert.seq_assuming`). -/
theorem outerThenSlotsDeferred_cert : (outerThenSlotsDeferred admitted bitsOf).Cert :=
  Stage.Cert.seq_assuming (input := id) (spartanOuterStage_cert admitted bitsOf)
    (routerSlotsDeferredStage_cert admitted bitsOf) (fun _ _ post inv => ⟨post, inv⟩)
    fun _ _ pre => pre

end BinaryJoltQed.Piop.Stages
