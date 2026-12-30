import BinaryJoltQed.Piop.Stages.Cycles.Mirror
import BinaryJoltQed.Piop.Stages.Memory.Bytecode

/-!
# From `memory.bytecode` to the address claim of `reduce.cycles`

`memory.bytecode` leaves the address claim `z_bc = ∑_e h_e R̃_e(a_bc)` (`BytecodePost`), and the
verifier passes `z_bc`, `a_bc`, the folds `h_e` and the cycle points to `reduce.cycles`, whose
input claim `CycleInputClaims.address` states `z_bc = ∑_q eq(a_bc, q) ∑_j w(j) BcRa(q, j)` with
the cycle weight `w(j) = ∑_e h_e E_e(j)` (`bytecodeWeight`). This file proves that the first
gives the second when the cycle record carries the output of `memory.bytecode`
(`RecordMatchesBytecode`) and `Bits₀`, sheet 0 of the trace (`tableBits`), is the committed bit
table `bits` read as field elements, and that the mirror identities of the tested bytecode chunks
are the mirror claim `BytecodeMirrorPending` at `r₃` and `a_bc`. It covers the RV64I public
program only. The tail composes `memory.bytecode` with `reduce.cycles` and discharges
`RecordMatchesBytecode` for the cycle record it builds (`recordMatchesBytecode_cycleRecordOf`,
`Piop/Stages/Tail.lean`).

The mirror claim `BytecodeMirrorRestricted` at `r₃` is sound: a tested bytecode chunk that is not
one-hot passes it with probability at most `log T / |F|` (`prob_bytecodeMirrorRestricted_le`), a
term that `router.cycles` charges within its round error, since `r₃` is its point.

## Main definitions

* `RecordMatchesBytecode`: the cycle record carries the output of `memory.bytecode`.

## Main statements

* `addressClaim_of_bytecodePost`: the true address claim of `memory.bytecode` is the address
  claim of `CycleInputClaims`.
* `bytecodeMirror_iff_pending`: the mirror identities of the tested bytecode chunks are the claim
  `BytecodeMirrorPending` that `memory.bytecode` leaves.
* `prob_bytecodeMirrorRestricted_le`: if a tested bytecode chunk is not one-hot,
  `BytecodeMirrorRestricted` holds at a uniform `r₃` with probability at most `log T / |F|`.

## References

* `crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::Output` (lines 50-59)
  holds the address point and claim.
* `crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::finish` (lines 467-501)
  computes the folds.
* `crates/binary-jolt-verifier/src/stages/reduce/cycles/chunk_mirror.rs::ChunkMirror::new_shared`
  (lines 69-70) slices the digit point of a bytecode chunk from `a_bc`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt)
open BinaryJoltQed.Protocol.Tables (BytecodeGroup)
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Verifier.Transcript (F128)

variable {admitted : Admitted} {O : OracleBundle}

/-- **The cycle record carries the output `y` of `memory.bytecode`**: its cycle points and
address point are those of `y`, its folds are `h_e = bytecodeFold` at `a_bc` in the group order
router, read, value, entry, next, and its address claim is `z_bc`.
`crates/binary-jolt-verifier/src/stages/memory/bytecode/verify.rs::Output` (lines 50-59) and
`finish` (lines 460-494) -/
structure RecordMatchesBytecode (y : BytecodeOutput admitted) (record : CycleRecord admitted) :
    Prop where
  /-- The router cycle point `r₃`. -/
  r₃ : pointOf record.r₃ = y.input.r₃
  /-- The read cycle point `r₄`. -/
  r₄ : pointOf record.r₄ = y.input.r₄
  /-- The value cycle point `r₅`. -/
  r₅ : pointOf record.r₅ = y.input.r₅
  /-- The address point `a_bc`. -/
  aBc : pointOf record.aBc = y.aBc
  /-- The folds `h_e`. -/
  folds : record.folds = #v[bytecodeFold y.input y.γ y.aBc .router,
    bytecodeFold y.input y.γ y.aBc .read, bytecodeFold y.input y.γ y.aBc .value,
    bytecodeFold y.input y.γ y.aBc .entry, bytecodeFold y.input y.γ y.aBc .next]
  /-- The address claim `z_bc`. -/
  address : record.claims.addressClaim = y.zBc

/-- A sum over the five groups. -/
private theorem group_sum {M : Type} [AddCommMonoid M] (g : BytecodeGroup → M) :
    ∑ e, g e = g .router + g .read + g .value + g .entry + g .next := by
  show ∑ e ∈ {.router, .read, .value, .entry, .next}, g e = _
  simp [add_assoc]

section Address

variable (view : TableView admitted O) (shape : CycleBatchShape admitted)

/-- **The true address claim of `memory.bytecode` is the address claim of `CycleInputClaims`**
(RV64I public program): when the cycle record carries the output `y` and `Bits₀` is the committed
bit table `bits` read as field elements, `z_bc = ∑_e h_e R̃_e(a_bc)` is
`∑_q eq(a_bc, q) ∑_j w(j) BcRa(q, j)`, since `R_e[q] = ∑_j E_e(j) BcRa(q, j)` and
`w(j) = ∑_e h_e E_e(j)`. -/
theorem addressClaim_of_bytecodePost (x : CycleInput view shape) (d : O.Data)
    (bits : BitTable admitted) (hbits : tableBits view d = fieldTable bits)
    (y : BytecodeOutput admitted) (agrees : RecordMatchesBytecode y x.base)
    (post : BytecodePost y bits) :
    x.base.claims.addressClaim = bytecodeAddressSum view shape x d := by
  have weight (j) : bytecodeWeight x j = ∑ e, bytecodeFold y.input y.γ y.aBc e *
      Tables.bytecodeCycleWeight y.input.r₃ y.input.r₄ y.input.r₅ e j := by
    rw [group_sum]
    simp only [bytecodeWeight, agrees.folds, ← agrees.r₃, ← agrees.r₄, ← agrees.r₅,
      Tables.bytecodeCycleWeight]
    rfl
  rw [agrees.address, post, trueAddressClaim, bytecodeAddressSum, hbits, agrees.aBc]
  simp only [weight, bytecodeReadTable, Tables.bytecodeWeighted, mleAt, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _))

end Address

section Layout

variable {L : StageLayout} (view : TableView L O) (shape : CycleBatchShape L)

/-- Digit `h` of slice `i` of consecutive slices from offset `o` is coordinate
`o + ∑_{i' < i} w_{i'} + h` of the point. -/
private theorem getD_chunkPoints {n : ℕ} (u : Fin n → F128) :
    ∀ (ws : List ℕ) (o i h : ℕ), i < ws.length → h < ws.getD i 0 →
      ((EvalContext.chunkPoints u ws o).getD i []).getD h 0 =
        EvalContext.coord u (o + (ws.take i).sum + h)
  | [], _, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | w :: ws, o, 0, h, _, hh => by
    simp only [List.getD_cons_zero] at hh
    simp [EvalContext.chunkPoints, List.getD_eq_getElem?_getD, hh]
  | w :: ws, o, i + 1, h, hi, hh => by
    simp only [EvalContext.chunkPoints, List.getD_cons_succ, List.take_succ_cons, List.sum_cons]
    rw [getD_chunkPoints u ws (o + w) i h (Nat.lt_of_succ_lt_succ hi) hh]
    congr 1
    omega

/-- **The digit point of a tested bytecode chunk is its slice of `a_bc`**: digit `h` of chunk
`c` is coordinate `∑_{c' < c} k_{c'} + h` of `a_bc`, the round `bytecodeMirrorRound`, as in the
slice `(a_bc, offset..offset + width)` of
`crates/binary-jolt-verifier/src/stages/reduce/cycles/chunk_mirror.rs::ChunkMirror::new_shared`
(lines 69-70). -/
private theorem digitPoint_bytecode (record : CycleRecord L)
    (c : {c // c ∈ bytecodeMirrorChunks L}) :
    digitPoint record c.val = pointOf record.aBc ∘ bytecodeMirrorRound L c := by
  have hc : c.val.val < L.widths.bytecode.length :=
    of_decide_eq_true (List.mem_filter.mp c.2).2
  have width : ((Layout.constraintChunks L.widths)[c.val]).2 =
      L.widths.bytecode[c.val.val] := by
    have chunk := Verifier.Stages.Reduce.getElem_constraintChunks_bytecode L.widths hc
    rw [Exec.chunkWidth_bytecodeChunk] at chunk
    exact congrArg Prod.snd chunk
  have length := Exec.length_chunkPoints (pointOf record.aBc) L.widths.bytecode 0
  have layout : record.digitPoints =
      EvalContext.chunkPoints (pointOf record.aBc) L.widths.bytecode 0 ++
        (EvalContext.chunkPoints (pointOf record.aRam) L.widths.ram 0 ++
          [List.ofFn (EvalContext.slice (pointOf record.x) 6 3),
            List.ofFn (EvalContext.slice (pointOf record.x) 9 3)]) := by
    simp only [CycleRecord.digitPoints, Verifier.Stages.Reduce.digitPoints,
      toArray_eq_ofFn_pointOf, Exec.chunkPointsAt_ofFn, Exec.slicePt_ofFn, Array.toList_ofFn,
      List.append_assoc]
  funext h
  have hh : h.val < L.widths.bytecode.getD c.val.val 0 := by
    rw [List.getD_eq_getElem _ _ hc]
    exact width ▸ h.isLt
  rw [digitPoint, layout, List.getD_append _ _ _ _ (by omega),
    getD_chunkPoints _ _ _ _ _ hc hh, Nat.zero_add, EvalContext.coord,
    dite_eq_left (bytecode_digit_lt L c.val hc h)]
  rfl

/-- Each tested bytecode chunk is a chunk of the mirror set, since it is wider than one bit. -/
private theorem exists_mirrorIndex (c : Fin (Layout.constraintChunks L.widths).length)
    (hc : c ∈ bytecodeMirrorChunks L) : ∃ k, mirrorIndex shape.mirror k = c := by
  have wide := (List.mem_filter.mp (List.mem_filter.mp hc).1).2
  have mem : c ∈ shape.mirror.chunks := by
    by_contra out
    exact absurd (shape.mirror.digitWidth_eq_one_of_not_mem c out) (bne_iff_ne.mp wide)
  have range : c ∈ Set.range (mirrorIndex shape.mirror) := by
    simpa only [mirrorIndex, Finset.range_orderEmbOfFin, Finset.mem_coe] using mem
  exact range

/-- **The bytecode mirror identities are the claim `BytecodeMirrorPending`** (RV64I public
program). When `Bits₀` is the committed bit table `bits` read as field elements, the mirror
identities of the chunks of `bytecodeMirrorChunks` hold exactly when the claim
`BytecodeMirrorPending` that `memory.bytecode` leaves holds at `r₃` and `a_bc`: the digit point
of each such chunk is its slice of `a_bc`, and the chunk is in the mirror set because it is wider
than one bit. -/
theorem bytecodeMirror_iff_pending (x : CycleInput view shape) (d : O.Data)
    (bits : L.BitTable) (hbits : tableBits view d = bitsField bits) :
    (∀ k, mirrorIndex shape.mirror k ∈ bytecodeMirrorChunks L →
        mirrorSum view shape x d k = ∏ p, digitPoint x.base (mirrorIndex shape.mirror k) p *
          (1 + digitPoint x.base (mirrorIndex shape.mirror k) p)) ↔
      BytecodeMirrorPending L (pointOf x.base.r₃) (pointOf x.base.aBc) bits := by
  constructor
  · intro h ⟨c, hc⟩
    obtain ⟨k, rfl⟩ := exists_mirrorIndex shape c hc
    have residual := (mirrorSum_eq_iff view shape x d k).1 (h k hc)
    rwa [hbits, digitPoint_bytecode x.base ⟨_, hc⟩] at residual
  · intro h k hk
    refine (mirrorSum_eq_iff view shape x d k).2 ?_
    rw [hbits, digitPoint_bytecode x.base ⟨_, hk⟩]
    exact h ⟨_, hk⟩

end Layout

open OracleComp in
open scoped ENNReal in
/-- **A bytecode chunk that is not one-hot passes the restricted mirror claim at `r₃` with
probability at most `t / |F|`**, for a uniform `r₃` of `t = log T` coordinates: the batched
residual of the bad chunk is nonzero (`OneHotMirror.batchedResidual_eq_zero_iff`), and
`BytecodeMirrorRestricted` needs it to vanish at `r₃` (`prob_fixedMirror_eq_zero_le`).
`memory.bytecode` reduces `BytecodeMirrorRestricted` to `BytecodeMirrorPending`, which
`bytecodeMirror_iff_pending` identifies with the mirror identities of `reduce.cycles`. In the
protocol `r₃` is the point of the rounds of `router.cycles`, which carries the mirror residuals
as its side family `routerMirrorSide` and charges this term within its round error
(`routerCyclesStage_cert`). -/
theorem prob_bytecodeMirrorRestricted_le (bits : BitTable admitted)
    (bad : ¬ ∀ c ∈ bytecodeMirrorChunks admitted,
      OneHotMirror.batchedResidual (mirrorFamily admitted.widths (fieldTable bits) c) = 0) :
    Pr{let r₃ ← $ᵗ (Fin admitted.logT → F128)}[BytecodeMirrorRestricted admitted r₃ bits] ≤
      (admitted.logT : ℝ≥0∞) / Fintype.card F128 := by
  obtain ⟨c, hc⟩ := not_forall.mp bad
  obtain ⟨mem, h⟩ := Classical.not_imp.mp hc
  exact (prEvent_mono _ _ _ fun _ holds => holds c mem).trans (prob_fixedMirror_eq_zero_le _ h)

end BinaryJoltQed.Piop.Stages
