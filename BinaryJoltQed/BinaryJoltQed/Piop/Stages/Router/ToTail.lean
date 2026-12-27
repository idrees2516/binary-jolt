import BinaryJoltQed.Piop.Stages.Cycles.Mirror
import BinaryJoltQed.Piop.Stages.Router.Cycles
import BinaryJoltQed.Piop.Stages.TailClaims

/-!
# From the output claims of `router.cycles` to the input claims of the tail

`router.cycles` leaves the slot point `x`, the cycle point `r₃`, its 18 sent values, and the
claims that the sent values are the factors at `r₃` and that the batched mirror residual of every
chunk vanishes at `r₃` (`routerCyclesStage_post`). The tail reads them as its input `TailInput`
(`RouterCyclesFeedsTail`). This file proves that these output claims are the claims of the tail
that `router.cycles` leaves:

* the claims of `reduce.cycles` that no stage of the tail leaves (`RouterCycleClaims`), at the
  cycle input built from any outputs of the memory stages (`routerCycleClaims_of_post`). The
  router fields `VariantBits`, `Pos₀`, `Pos₁` and `ShouldBranch` are sent values. The mirror
  identity of a chunk holds at every digit point, since the residual of every chunk vanishes at
  `r₃` as a polynomial in the digit variables, so the identities of the untested chunks need no
  fact about their digit points. The added column claims and the tensor claims are not claims of
  `router.cycles`: the lemma takes them as hypotheses;
* the four read claims of `memory.read` at `(p, r₃)` (`readClaims_of_post`);
* the restricted mirror claims of `memory.read` and `memory.bytecode` at `r₃`
  (`ramMirrorRestricted_of_post`, `bytecodeMirrorRestricted_of_post`).

`reduce.cycles` reads the committed data through the trace view `view` and `router.cycles`
through the bit table `bitsOf d`; `routerCycleClaims_of_post` passes between them with
`TableAgrees`.

## Main definitions

* `RouterCyclesFeedsTail`: the tail input carries the output of `router.cycles`.

## Main statements

* `routerCycleClaims_of_post`: the output claims of `router.cycles` give `RouterCycleClaims`.
* `readClaims_of_post`: they give the read claims of `memory.read`.
* `ramMirrorRestricted_of_post`, `bytecodeMirrorRestricted_of_post`: they give the restricted
  mirror claims.

## References

* `crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::from_upstream` (lines 259-280),
  `crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::from_upstream`
  (lines 124-146) and
  `crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::from_upstream`
  (lines 171-279): the later stages read the output of `router.cycles`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (slice)
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Verifier.Transcript (F128)

variable {admitted : Admitted} {O : OracleBundle} {view : TableView admitted O}
  {shape : CycleBatchShape admitted}

/-- **The tail input `t` carries the output `y` of `router.cycles`**: its slot point and cycle point
are those of `y`, and its claimed values are the sent values of `y` of the same name. Rust reads
them so in
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::from_upstream` (lines 259-280),
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::from_upstream`
(lines 124-146) and
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::from_upstream`
(lines 171-279). -/
structure RouterCyclesFeedsTail (y : RouterCyclesOutput admitted) (t : TailInput view shape) :
    Prop where
  /-- The slot point. -/
  x : t.x = y.x
  /-- The cycle point `r₃`. -/
  r₃ : t.r₃ = y.r₃
  /-- `Rs1(p, r₃)`, read by `memory.read`. -/
  rs1 : t.rs1Value = y.values.rs1
  /-- `Rs2(p, r₃)`. -/
  rs2 : t.rs2Value = y.values.rs2
  /-- `RdPre(p, r₃)`. -/
  rdPre : t.rdPreValue = y.values.rdPre
  /-- `RamRead(p, r₃)`. -/
  ramRead : t.ramReadValue = y.values.ramRead
  /-- The fetched claims that `memory.bytecode` reads: `Imm`. -/
  imm : t.fetched.imm = y.values.imm
  /-- `FallThroughPC`. -/
  fallThroughPC : t.fetched.fallThroughPC = y.values.fallThroughPC
  /-- `PCPlusImm`. -/
  pcPlusImm : t.fetched.pcPlusImm = y.values.pcPlusImm
  /-- `PC`. -/
  pc : t.fetched.pc = y.values.pc
  /-- `NextPC`. -/
  nextPC : t.fetched.nextPC = y.values.nextPC
  /-- `Variant`. -/
  variant : t.fetched.variant = y.values.variant
  /-- `ShiftKind`. -/
  shiftKind : t.fetched.shiftKind = y.values.shiftKind
  /-- `AccessKind`. -/
  accessKind : t.fetched.accessKind = y.values.accessKind
  /-- `KeyKind`. -/
  keyKind : t.fetched.keyKind = y.values.keyKind
  /-- `Branch`. -/
  branch : t.fetched.branch = y.values.branch
  /-- `VariantBits(x_{0:10}, r₃)`, read by `reduce.cycles`. -/
  variantBits : t.variantBits = y.values.variantBits
  /-- `Pos₀(x_{6:9}, r₃)`. -/
  pos₀ : t.posRa0 = y.values.pos0
  /-- `Pos₁(x_{9:12}, r₃)`. -/
  pos₁ : t.posRa1 = y.values.pos1
  /-- `ShouldBranch(r₃)`. -/
  shouldBranch : t.shouldBranch = y.values.shouldBranch

variable {bitsOf : O.Data → BitTable admitted} {y : RouterCyclesOutput admitted} {d : O.Data}
  {x : TailInput view shape}

/-- A table read at `(u, r)` is its two-part value there. -/
private theorem tableAt_eq_twoPartValue {n m : ℕ} (u : Fin n → F128) (r : Fin m → F128)
    (T : Fin (2 ^ n) → Fin (2 ^ m) → F128) : tableAt u r T = twoPartValue u r T :=
  rfl

/-- The sent values that the later stages read, as the openings of `routerOpenings`. -/
private theorem routerOpenings_fields (w : BitTable admitted) (s : Fin 17 → F128)
    (r : Fin admitted.logT → F128) :
    (routerOpenings w s r).rs1 =
        twoPartValue (slice s 0 6) r (Tables.rs1 admitted.widths (fieldTable w) admitted.pub) ∧
      (routerOpenings w s r).rs2 =
        twoPartValue (slice s 0 6) r (Tables.rs2 admitted.widths (fieldTable w) admitted.pub) ∧
      (routerOpenings w s r).rdPre =
        twoPartValue (slice s 0 6) r (Tables.rdPre admitted.widths (fieldTable w) admitted.pub) ∧
      (routerOpenings w s r).ramRead =
        twoPartValue (slice s 0 6) r (Tables.ramRead admitted.widths (fieldTable w) admitted.pub) ∧
      (routerOpenings w s r).variantBits =
        twoPartValue (slice s 0 10) r (Tables.variantBits admitted.widths (fieldTable w)) ∧
      (routerOpenings w s r).pos0 =
        twoPartValue (slice s 6 3) r (Tables.posTable (fieldTable w) 0) ∧
      (routerOpenings w s r).pos1 =
        twoPartValue (slice s 9 3) r (Tables.posTable (fieldTable w) 1) ∧
      (routerOpenings w s r).shouldBranch =
        ∑ j, Protocol.eq r (Protocol.bits j) * Tables.sbTable (fieldTable w) j := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [routerOpenings, EvalContext.mleAt]

/-- **The output claims of `router.cycles` give the claims of `reduce.cycles` that no stage of
the tail leaves**, at the cycle input built from the tail input `x` and any outputs `r`, `z`, `b`
of `memory.read`, `memory.value` and `memory.bytecode`, when `x` carries the output `y` of
`router.cycles` and the two readings of the committed data agree:

* `VariantBits`, `Pos₀`, `Pos₁`, `ShouldBranch` are sent values of `y`, which the output claims
  say are the factors at `r₃` (`routerOpenings`);
* the mirror identity of each chunk of the mirror set is the vanishing of its batched residual at
  `r₃` and the chunk's digit point (`mirrorSum_eq_iff`), which `ChunkMirrorsRestricted` gives at
  every digit point. So it holds for every chunk, tested or not;
* the added column claims (`added`) and the tensor claims (`family`) are not among the 18 sent
  values. The added column claims are:
  - the straddle claims, formed only with a straddle link draw
    (`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::from_upstream`,
    lines 221-233);
  - the IncLink claim, formed from the Memory member's value `inc`, which is sent only with
    Zicclsm (`CyclesShape::native_reads` at
    `crates/binary-jolt-verifier/src/stages/router/cycles/shape.rs:170`), or from a port link
    (`from_upstream`, lines 234-240);
  - the bridge claim, which is `None` on this path (line 263).

  The RV64I stage modelled here forms none of them. The tensor claims come from the family
  records. The lemma takes both as hypotheses, in the form of
  `RouterCycleClaims`. -/
theorem routerCycleClaims_of_post (agree : TableAgrees view bitsOf)
    (post : (routerCyclesStage admitted bitsOf).Post y d) (feeds : RouterCyclesFeedsTail y x)
    (added : ∀ i, (x.added i).value = ∑ j, Protocol.eq x.r₃ (Protocol.bits j) *
      ∑ c, (x.added i).columnWeight c * view.traceRow d j c)
    (family : ∀ i, (x.family i).value = ∑ j, ∑ c, (x.family i).weight j c * view.cells d j c)
    (r : ReadStageOutput admitted) (z : ValueOutput admitted) (b : BytecodeOutput admitted) :
    RouterCycleClaims view shape (cycleInputOf x r z b) d := by
  obtain ⟨values, mirror⟩ := (routerCyclesStage_post bitsOf y d).1 post
  obtain ⟨-, -, -, -, variantBits, pos₀, pos₁, shouldBranch⟩ :=
    routerOpenings_fields (bitsOf d) y.x y.r₃
  rw [← values] at variantBits pos₀ pos₁ shouldBranch
  have bits : tableBits view d = fieldTable (bitsOf d) := agree d
  have pointX : pointOf (cycleInputOf x r z b).base.x = y.x := (pointOf_ofFn x.x).trans feeds.x
  have pointR : pointOf (cycleInputOf x r z b).base.r₃ = x.r₃ := pointOf_ofFn x.r₃
  refine ⟨?_, ?_, ?_, ?_, ?_, family, fun k _ _ => (mirrorSum_eq_iff view shape _ d k).2 ?_⟩
  · rw [pointX, pointR, feeds.r₃, bits, tableAt_eq_twoPartValue]
    exact feeds.variantBits.trans variantBits
  · rw [pointX, pointR, feeds.r₃, bits, tableAt_eq_twoPartValue]
    exact feeds.pos₀.trans pos₀
  · rw [pointX, pointR, feeds.r₃, bits, tableAt_eq_twoPartValue]
    exact feeds.pos₁.trans pos₁
  · rw [pointR, feeds.r₃, bits]
    exact feeds.shouldBranch.trans shouldBranch
  · rw [pointR]
    exact added
  · rw [pointR, feeds.r₃, bits]
    exact mirror.eval_eq_zero _ _

/-- **The output claims of `router.cycles` give the read claims of `memory.read`**: the claimed
`Rs1`, `Rs2`, `RdPre`, `RamRead` at `(p, r₃)` with `p = x_{0:6}` are the sent values of `y`, which
are the true openings (the fields `rs1` to `ramRead` of `InputHolds`). -/
theorem readClaims_of_post (post : (routerCyclesStage admitted bitsOf).Post y d)
    (feeds : RouterCyclesFeedsTail y x) :
    x.rs1Value =
        twoPartValue (slice x.x 0 6) x.r₃ (Tables.rs1 admitted.widths (fieldTable (bitsOf d))
          admitted.pub) ∧
      x.rs2Value =
        twoPartValue (slice x.x 0 6) x.r₃ (Tables.rs2 admitted.widths (fieldTable (bitsOf d))
          admitted.pub) ∧
      x.rdPreValue =
        twoPartValue (slice x.x 0 6) x.r₃ (Tables.rdPre admitted.widths (fieldTable (bitsOf d))
          admitted.pub) ∧
      x.ramReadValue =
        twoPartValue (slice x.x 0 6) x.r₃ (Tables.ramRead admitted.widths (fieldTable (bitsOf d))
          admitted.pub) := by
  obtain ⟨values, -⟩ := (routerCyclesStage_post bitsOf y d).1 post
  obtain ⟨rs1, rs2, rdPre, ramRead, -⟩ := routerOpenings_fields (bitsOf d) y.x y.r₃
  rw [← values] at rs1 rs2 rdPre ramRead
  rw [feeds.x, feeds.r₃]
  exact ⟨feeds.rs1.trans rs1, feeds.rs2.trans rs2, feeds.rdPre.trans rdPre,
    feeds.ramRead.trans ramRead⟩

/-- **The output claims of `router.cycles` give the restricted RAM mirror claim** that
`memory.read` reduces, at the cycle point `r₃` of the tail input. -/
theorem ramMirrorRestricted_of_post (post : (routerCyclesStage admitted bitsOf).Post y d)
    (feeds : RouterCyclesFeedsTail y x) : RamMirrorRestricted admitted x.r₃ (bitsOf d) :=
  feeds.r₃ ▸ post.2.ram

/-- **The output claims of `router.cycles` give the restricted bytecode mirror claim** that
`memory.bytecode` reduces, at the cycle point `r₃` of the tail input
(`TailInputHolds.bytecodeMirror`). -/
theorem bytecodeMirrorRestricted_of_post (post : (routerCyclesStage admitted bitsOf).Post y d)
    (feeds : RouterCyclesFeedsTail y x) : BytecodeMirrorRestricted admitted x.r₃ (bitsOf d) :=
  feeds.r₃ ▸ post.2.bytecode

end BinaryJoltQed.Piop.Stages
