import BinaryJoltQed.Piop.Stages.TailClaims
import BinaryJoltQed.Piop.Stages.Tail.Committed

/-!
# The claims that the stages of the committed RV64I tail pass to `reduce.cycles`

In the committed tail `reduce.cycles` reads the folds `h_e` that committed `memory.bytecode`
computed from the prover-sent static columns (`committedCycleRecordOf`). Its address claim is
`z_bc = ∑_q eq(a_bc, q) ∑_j W_bc(j) BcRa(q, j)`, with the read-address table `BcRa` of the
bytecode (`Tables.bcRa`) and the cycle weight `W_bc(j) = ∑_e h_e E_e(j)` (`bytecodeWeight`),
where `E_e` is the cycle weight of the bytecode group `e` (`Tables.bytecodeCycleWeight`). The
weighted table of group `e` is `R_e[q] = ∑_j E_e(j) BcRa(q, j)` (`bytecodeReadTable`), so the
address claim is the claim `z_bc = ∑_e h_e R̃_e(a_bc)` that committed `memory.bytecode` leaves
with the same folds (`bytecodeAddressSum_eq_addressClaimWithFolds`), whether or not the sent
columns are true. The other input claims of `reduce.cycles` do not read the folds and are those
of the public tail.

`committedCycleInputClaims_iff` uses this to prove, in both directions, that the input claims of
`reduce.cycles` are the claims that the memory stages leave and the claims that no stage of the
tail leaves. `rv64iCommittedTail_cert` (`Piop/Stages/Tail/CommittedCert.lean`) consumes it.

## Main definitions

* `RecordMatchesBytecodeCommitted`: the cycle record carries the output of committed
  `memory.bytecode`, its folds included.
* `CommittedCycleClaimsOfMemory`: the input claims of `reduce.cycles`, sorted by the stage that
  leaves each.

## Main statements

* `recordMatchesBytecodeCommitted_committedCycleRecordOf`: the committed cycle record carries
  the output of `memory.bytecode` when that output keeps its input.
* `bytecodeAddressSum_eq_addressClaimWithFolds`, `addressClaim_of_bytecodeCommittedPost`: the
  address sum of `reduce.cycles` is the address claim with the output folds.
* `committedRouterCycleClaims_transport`: the claims that no stage of the tail leaves hold at
  every output of the memory stages once they hold at one.
* `committedCycleInputClaims_iff`: the input claims of `reduce.cycles` are the claims that the
  earlier stages leave.

## References

* `crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::from_upstream`
  (lines 171-279) reads the claims of the memory stages, and the sent folds at lines 185-188.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive
open BinaryJoltQed.Protocol
open BinaryJoltQed.Protocol.EvalContext (mleAt slice)
open BinaryJoltQed.Protocol.Tables (BytecodeGroup)
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Verifier.Transcript (F128)

variable {admitted : Admitted} {O : OracleBundle}

/-- **The cycle record carries the output `y` of committed `memory.bytecode`**: its cycle points
and address point are those of `y`, its folds are the output folds `y.folds` in the group order
router, read, value, entry, next, and its address claim is `z_bc`.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::from_upstream`
(lines 171-279) -/
structure RecordMatchesBytecodeCommitted (y : BytecodeCommittedOutput admitted)
    (record : CycleRecord admitted) : Prop where
  /-- The router cycle point `r₃`. -/
  r₃ : pointOf record.r₃ = y.input.r₃
  /-- The read cycle point `r₄`. -/
  r₄ : pointOf record.r₄ = y.input.r₄
  /-- The value cycle point `r₅`. -/
  r₅ : pointOf record.r₅ = y.input.r₅
  /-- The address point `a_bc`. -/
  aBc : pointOf record.aBc = y.aBc
  /-- The folds `h_e`. -/
  folds : record.folds =
    #v[y.folds .router, y.folds .read, y.folds .value, y.folds .entry, y.folds .next]
  /-- The address claim `z_bc`. -/
  address : record.claims.addressClaim = y.zBc

variable {view : TableView admitted O} {shape : CycleBatchShape admitted}

/-- **The committed cycle record carries the output of `memory.bytecode`** when that output keeps
the input `bytecodeInputOf x y z` it was given. -/
theorem recordMatchesBytecodeCommitted_committedCycleRecordOf (x : TailInput view shape)
    (y : ReadStageOutput admitted) (z : ValueOutput admitted)
    (b : BytecodeCommittedOutput admitted) (keeps : b.input = bytecodeInputOf x y z) :
    RecordMatchesBytecodeCommitted b (committedCycleRecordOf x y z b) where
  r₃ := by rw [keeps]; exact pointOf_ofFn _
  r₄ := by rw [keeps]; exact pointOf_ofFn _
  r₅ := by rw [keeps]; exact pointOf_ofFn _
  aBc := pointOf_ofFn _
  folds := rfl
  address := rfl

/-- A sum over the five groups. -/
private theorem sum_five_groups {M : Type} [AddCommMonoid M] (g : BytecodeGroup → M) :
    ∑ e, g e = g .router + g .read + g .value + g .entry + g .next := by
  show ∑ e ∈ {.router, .read, .value, .entry, .next}, g e = _
  simp [add_assoc]

variable (view shape) in
/-- **The address sum of `reduce.cycles` is the address claim with the output folds**: when the
cycle record carries the output `y` of committed `memory.bytecode` and `Bits₀` is the committed
bit table `bits` read as field elements, `∑_q eq(a_bc, q) ∑_j W_bc(j) BcRa(q, j)` is
`∑_e h_e R̃_e(a_bc)`, since `R_e[q] = ∑_j E_e(j) BcRa(q, j)` and `W_bc(j) = ∑_e h_e E_e(j)`. This
holds for any folds `h_e`, in particular for folds of false sent columns. -/
theorem bytecodeAddressSum_eq_addressClaimWithFolds (x : CycleInput view shape) (d : O.Data)
    (bits : BitTable admitted) (hbits : tableBits view d = fieldTable bits)
    (y : BytecodeCommittedOutput admitted)
    (agrees : RecordMatchesBytecodeCommitted y x.base) :
    bytecodeAddressSum view shape x d = addressClaimWithFolds y.input y.aBc y.folds bits := by
  have weight (j) : bytecodeWeight x j = ∑ e, y.folds e *
      Tables.bytecodeCycleWeight y.input.r₃ y.input.r₄ y.input.r₅ e j := by
    rw [sum_five_groups]
    simp only [bytecodeWeight, agrees.folds, ← agrees.r₃, ← agrees.r₄, ← agrees.r₅,
      Tables.bytecodeCycleWeight]
    rfl
  rw [addressClaimWithFolds, bytecodeAddressSum, hbits, agrees.aBc]
  simp only [weight, bytecodeReadTable, Tables.bytecodeWeighted, mleAt, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  refine Eq.symm (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)))

variable (view shape) in
/-- **The address claim of `reduce.cycles` holds when that of committed `memory.bytecode`
does**, the committed analogue of `addressClaim_of_bytecodePost`: when the cycle record carries
the output `y` and the two readings of the data agree, `z_bc = ∑_e h_e R̃_e(a_bc)` with the output
folds gives `z_bc = bytecodeAddressSum`. -/
theorem addressClaim_of_bytecodeCommittedPost (x : CycleInput view shape) (d : O.Data)
    (bits : BitTable admitted) (hbits : tableBits view d = fieldTable bits)
    (y : BytecodeCommittedOutput admitted)
    (agrees : RecordMatchesBytecodeCommitted y x.base)
    (post : y.zBc = addressClaimWithFolds y.input y.aBc y.folds bits) :
    x.base.claims.addressClaim = bytecodeAddressSum view shape x d := by
  rw [bytecodeAddressSum_eq_addressClaimWithFolds view shape x d bits hbits y agrees,
    agrees.address]
  exact post

/-- **The claims of `reduce.cycles` that no stage of the tail leaves do not depend on the memory
stages**, at the committed cycle input: they read the slot point, `r₃`, the router claims, the
added column claims and the tensor claims of the tail input, and the untested mirror identities,
which read only `x_s` and `r₃` (`untestedMirror_transport`). -/
theorem committedRouterCycleClaims_transport {x : TailInput view shape} {d : O.Data}
    {y y' : ReadStageOutput admitted} {z z' : ValueOutput admitted}
    {b b' : BytecodeCommittedOutput admitted}
    (h : RouterCycleClaims view shape (committedCycleInputOf x y z b) d) :
    RouterCycleClaims view shape (committedCycleInputOf x y' z' b') d := by
  have px (y z b) : (committedCycleInputOf x y z b).base.x = Vector.ofFn x.x := rfl
  have pr (y z b) : (committedCycleInputOf x y z b).base.r₃ = Vector.ofFn x.r₃ := rfl
  have cv (y z b) : (committedCycleInputOf x y z b).base.claims.variantBits = x.variantBits := rfl
  have c₀ (y z b) : (committedCycleInputOf x y z b).base.claims.posRa0 = x.posRa0 := rfl
  have c₁ (y z b) : (committedCycleInputOf x y z b).base.claims.posRa1 = x.posRa1 := rfl
  have cs (y z b) :
      (committedCycleInputOf x y z b).base.claims.shouldBranch = x.shouldBranch := rfl
  have ca (y z b) : (committedCycleInputOf x y z b).added = x.added := rfl
  have cf (y z b) : (committedCycleInputOf x y z b).family = x.family := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun k h₁ h₂ => untestedMirror_transport _ _ d k
    ((px y z b).trans (px y' z' b').symm) ((pr y z b).trans (pr y' z' b').symm) h₁ h₂
    (h.mirror k h₁ h₂)⟩
  · simpa only [px, pr, cv] using h.variantBits
  · simpa only [px, pr, c₀] using h.pos₀
  · simpa only [px, pr, c₁] using h.pos₁
  · simpa only [pr, cs] using h.shouldBranch
  · simpa only [pr, ca] using h.added
  · simpa only [cf] using h.family

variable (view shape) in
/-- **The input claims of `reduce.cycles` in the committed tail, sorted by the stage that leaves
each**, at the committed cycle input built from the tail input `x` and the outputs `y`, `z`, `b`
of the memory stages, about the bit table `bits`: as `CycleClaimsOfMemory`, with the address
claim `z_bc = ∑_e h_e R̃_e(a_bc)` of committed `memory.bytecode` at its output folds. -/
structure CommittedCycleClaimsOfMemory (x : TailInput view shape) (y : ReadStageOutput admitted)
    (z : ValueOutput admitted) (b : BytecodeCommittedOutput admitted) (d : O.Data)
    (bits : BitTable admitted) : Prop where
  /-- The claims of `reduce.cycles` that no stage of the tail leaves. -/
  router : RouterCycleClaims view shape (committedCycleInputOf x y z b) d
  /-- The address claim of committed `memory.bytecode`, with its output folds. -/
  address : b.zBc = addressClaimWithFolds b.input b.aBc b.folds bits
  /-- The bytecode mirror claim at `r₃` and `a_bc`, from committed `memory.bytecode`. -/
  bytecodeMirror : BytecodeMirrorPending admitted x.r₃ b.aBc bits
  /-- `RamRa(a_ram, r₄)`, from `memory.read`. -/
  ramRaRead : y.openings.values.ramRa =
    twoPartValue y.openings.aRam y.openings.r₄ (Tables.ramRa admitted.widths (fieldTable bits))
  /-- The RAM mirror claim at `r₃` and `a_ram`, from `memory.read`. -/
  ramMirror : RamMirrorPending admitted x.r₃ y.openings.aRam bits
  /-- `RamRa(a_ram, r₅)`, from `memory.value`. -/
  ramRaVal : z.values.ramRa = (valueOpenings bits y.openings.aRam (slice x.x 0 6) z.r₅).ramRa
  /-- `Inc(p, r₅)`, from `memory.value`. -/
  inc : z.values.inc = (valueOpenings bits y.openings.aRam (slice x.x 0 6) z.r₅).inc

/-- **The input claims of `reduce.cycles` are the claims that the earlier stages leave**, in both
directions, at the committed cycle input built from the outputs `y`, `z`, `b`, when `b` keeps its
input and the two readings of the committed data agree. The address claim is that of committed
`memory.bytecode` (`bytecodeAddressSum_eq_addressClaimWithFolds`); the other claims are split as
in `cycleInputClaims_iff`. -/
theorem committedCycleInputClaims_iff {x : TailInput view shape} {y : ReadStageOutput admitted}
    {z : ValueOutput admitted} {b : BytecodeCommittedOutput admitted} {d : O.Data}
    {bits : BitTable admitted} (agrees : tableBits view d = fieldTable bits)
    (keep : b.input = bytecodeInputOf x y z) :
    CycleInputClaims view shape (committedCycleInputOf x y z b) d ↔
      CommittedCycleClaimsOfMemory view shape x y z b d bits := by
  have pr₃ : pointOf (committedCycleInputOf x y z b).base.r₃ = x.r₃ := pointOf_ofFn _
  have pa : pointOf (committedCycleInputOf x y z b).base.aRam = y.openings.aRam := pointOf_ofFn _
  have pr₄ : pointOf (committedCycleInputOf x y z b).base.r₄ = y.openings.r₄ := pointOf_ofFn _
  have pr₅ : pointOf (committedCycleInputOf x y z b).base.r₅ = z.r₅ := pointOf_ofFn _
  have px : pointOf (committedCycleInputOf x y z b).base.x = x.x := pointOf_ofFn _
  have pb : pointOf (committedCycleInputOf x y z b).base.aBc = b.aBc := pointOf_ofFn _
  have ramRead : tableAt (pointOf (committedCycleInputOf x y z b).base.aRam)
      (pointOf (committedCycleInputOf x y z b).base.r₄)
        (Tables.ramRa admitted.widths (tableBits view d)) =
      twoPartValue y.openings.aRam y.openings.r₄
        (Tables.ramRa admitted.widths (fieldTable bits)) := by
    rw [pa, pr₄, agrees]
    rfl
  have ramVal : tableAt (pointOf (committedCycleInputOf x y z b).base.aRam)
      (pointOf (committedCycleInputOf x y z b).base.r₅)
        (Tables.ramRa admitted.widths (tableBits view d)) =
      (valueOpenings bits y.openings.aRam (slice x.x 0 6) z.r₅).ramRa := by
    rw [pa, pr₅, agrees]
    exact (mleAt_mleAt_eq_twoPartValue _ _ _).symm
  have inc : tableAt (slice (pointOf (committedCycleInputOf x y z b).base.x) 0 6)
      (pointOf (committedCycleInputOf x y z b).base.r₅) (Tables.incTable (tableBits view d)) =
      (valueOpenings bits y.openings.aRam (slice x.x 0 6) z.r₅).inc := by
    rw [px, pr₅, agrees]
    exact (mleAt_mleAt_eq_twoPartValue _ _ _).symm
  have record := recordMatchesBytecodeCommitted_committedCycleRecordOf x y z b keep
  have sum := bytecodeAddressSum_eq_addressClaimWithFolds view shape
    (committedCycleInputOf x y z b) d bits agrees b record
  have ram := ramMirror_iff_pending view shape (committedCycleInputOf x y z b) d bits agrees
  rw [pr₃, pa] at ram
  have bc := bytecodeMirror_iff_pending view shape (committedCycleInputOf x y z b) d bits agrees
  rw [pr₃, pb] at bc
  constructor
  · intro h
    exact ⟨⟨h.variantBits, h.pos₀, h.pos₁, h.shouldBranch, h.added, h.family,
      fun k _ _ => h.mirror k⟩, record.address.symm.trans (h.address.trans sum),
      bc.mp fun k _ => h.mirror k, h.ramRaRead.trans ramRead, ram.mp fun k _ => h.mirror k,
      h.ramRaVal.trans ramVal, h.inc.trans inc⟩
  · intro h
    refine ⟨addressClaim_of_bytecodeCommittedPost view shape _ d bits agrees b record h.address,
      h.ramRaRead.trans ramRead.symm, h.ramRaVal.trans ramVal.symm, h.router.variantBits,
      h.router.pos₀, h.router.pos₁, h.router.shouldBranch, h.inc.trans inc.symm, h.router.added,
      h.router.family, fun k => ?_⟩
    by_cases hr : mirrorIndex shape.mirror k ∈ ramMirrorChunks admitted
    · exact ram.mpr h.ramMirror k hr
    by_cases hb : mirrorIndex shape.mirror k ∈ bytecodeMirrorChunks admitted
    · exact bc.mpr h.bytecodeMirror k hb
    exact h.router.mirror k hr hb

end BinaryJoltQed.Piop.Stages
