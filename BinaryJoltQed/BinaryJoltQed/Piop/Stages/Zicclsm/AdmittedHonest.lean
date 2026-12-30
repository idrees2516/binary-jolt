import BinaryJoltQed.Piop.Stages.Zicclsm.Admitted
import BinaryJoltQed.Piop.Stages.Zicclsm.Placement
import BinaryJoltQed.Piop.Stages.Zicclsm.RowsHonest

/-!
# The honest straddle rows of the admitted instance

For the admitted Zicclsm instance, the honest writer fills the declared families' rectangles
with the live records of each family, the census's live count of them. When the placement is
valid and the committed data holds that arrangement, the decoded rows of the instance are the
live records followed by blank rows, and their digits are one-hot: the honest prover meets the
one-hot part of the input claims. The placement is valid when it is the segment allocator's
(`ZicclsmAdmitted.PlacementAllocated`). `ZicclsmAdmitted` does not carry that premise, so the
results here take it as the hypothesis `hp`.

## Main definitions

* `ZicclsmAdmitted.Declared`, `ZicclsmAdmitted.liveCount`: the declared families and the live
  count of each family.

* `straddleExponents`, `placedStraddles`: the size exponents of the straddle segments, and the
  split of the allocator's rectangles per family.
* `ZicclsmAdmitted.PlacementAllocated`: the placement is the allocator's (unproved).

## Main statements

* `ZicclsmPlacement.valid_of_allocate`, `ZicclsmAdmitted.placement_valid`: the allocator's
  placement is valid.
* `ZicclsmAdmitted.straddleRowsOf_eq_honest`: the decoded rows are the honest rows.
* `ZicclsmAdmitted.straddleDigitsOneHot_of_honest`: the honest rows meet `StraddleDigitsOneHot`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive (OracleBundle)
open BinaryJoltQed.Piop.Straddle (Family Projected)
open BinaryJoltQed.Piop.Integer.Records (dyadicRanges)
open SegmentAllocator (allocate allocate_valid)

/-! ## The allocated placement -/

/-- **The size exponents of a family's straddle rectangles**, segment-major and span-minor: the
segment of $2^{w}$ cells per record and the span of $2^{h}$ ranks request $2^{w + h}$ cells. An
absent family has none.
`crates/binary-jolt-verifier/src/stages/link/binary/descriptor/retained.rs::build_straddles`
(lines 61-76), with `crates/binary-jolt-arith/src/straddle/geometry.rs::Segment::log_size`
(lines 31-38) -/
def straddleExponents (logT logKRam : ℕ) (ranks : Family → ℕ) (declared : Family → Bool)
    (family : Family) : List ℕ :=
  if declared family then
    (segmentOrder family (straddleDigitWidths logT) (straddleDigitWidths logKRam)).flatMap
      fun segment => (dyadicRanges (ranks family)).map fun span => segment.logSize + span.2
  else []

/-- **The straddle rectangles of each family**: the load family's `counts .load` rectangles,
then the store family's `counts .store`.
`crates/binary-jolt-verifier/src/statement/straddle.rs::placed_straddles` (lines 368-392) -/
def placedStraddles (counts : Family → ℕ) (rects : List StraddleRect) :
    Family → List StraddleRect
  | .load => rects.take (counts .load)
  | .store => (rects.drop (counts .load)).take (counts .store)

/-- The position of a family's first rectangle among the straddle rectangles. -/
private def familyStart (counts : Family → ℕ) : Family → ℕ
  | .load => 0
  | .store => counts .load

private theorem getElem?_flatMap_uniform {α β γ : Type} (L : List α) (M : List β)
    (g : α → β → γ) {s p : ℕ} (hs : s < L.length) (hp : p < M.length) :
    (L.flatMap fun a => M.map (g a))[s * M.length + p]? = some (g L[s] M[p]) := by
  induction L generalizing s with
  | nil => simp at hs
  | cons a L ih =>
    cases s with
    | zero =>
      rw [Nat.zero_mul, Nat.zero_add, List.flatMap_cons,
        List.getElem?_append_left (by simpa using hp)]
      simp [hp]
    | succ s =>
      rw [List.flatMap_cons, Nat.succ_mul,
        show s * M.length + M.length + p = M.length + (s * M.length + p) by omega,
        List.getElem?_append_right (by simp)]
      simpa using ih (by simp at hs; omega)

section Allocated

variable {logT logKRam : ℕ} {ranks : Family → ℕ} {declared : Family → Bool}

private theorem length_straddleExponents {family : Family} (hd : declared family = true) :
    (straddleExponents logT logKRam ranks declared family).length =
      (segmentOrder family (straddleDigitWidths logT) (straddleDigitWidths logKRam)).length *
        (dyadicRanges (ranks family)).length := by
  simp [straddleExponents, hd, List.length_flatMap, List.map_const', List.sum_replicate]

/-- **The allocator's placement is valid**: when the allocator places, after some preceding
segments `pre`, the straddle segments of the declared families, the per-family split of its
rectangles is disjoint, inside the committed table and sized to the pieces
(`SegmentAllocator.allocate_valid`). -/
theorem ZicclsmPlacement.valid_of_allocate {placement : ZicclsmPlacement} {used : ℕ}
    {pre : List ℕ} {rects : List StraddleRect}
    (h : allocate logT used (pre ++ (straddleExponents logT logKRam ranks declared .load ++
      straddleExponents logT logKRam ranks declared .store)) =
        some (placement.logCommittedSheets, rects))
    (hrects : placement.rects = placedStraddles
      (fun f => (straddleExponents logT logKRam ranks declared f).length)
      (rects.drop pre.length)) :
    placement.Valid ranks logT logKRam fun f => declared f = true := by
  set E := straddleExponents logT logKRam ranks declared with hE
  set counts : Family → ℕ := fun f => (E f).length with hcounts
  obtain ⟨-, hlen, hin, hap⟩ := allocate_valid h
  have hlen' : rects.length = pre.length + (counts .load + counts .store) := by
    simp [hlen, counts]
  have hat : ∀ f i r, (placement.rects f)[i]? = some r →
      i < counts f ∧ rects[pre.length + (familyStart counts f + i)]? = some r ∧
        (pre ++ (E .load ++ E .store))[pre.length + (familyStart counts f + i)]? =
          (E f)[i]? := by
    intro f i r hr
    rw [hrects] at hr
    cases f <;> simp only [placedStraddles, List.getElem?_take, List.getElem?_drop] at hr <;>
      split_ifs at hr with hi <;>
      simp only [familyStart, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, Nat.zero_add] at hr ⊢
    · exact ⟨hi, hr, List.getElem?_append_left hi⟩
    · exact ⟨hi, hr, List.getElem?_append_right (Nat.le_add_right _ _) |>.trans
        (by rw [Nat.add_sub_cancel_left])⟩
  refine ⟨fun f r hr => ?_, fun f f' i i' r r' hr hr' hne => ?_, fun f hd => ?_,
    fun f hd s hs p hp r hr => ?_⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
    have := (hin _ r (hat f i r hi).2.1).1
    exact ⟨this.2.2.1, this.2.2.2⟩
  · obtain ⟨hi, hr, -⟩ := hat f i r hr
    obtain ⟨hi', hr', -⟩ := hat f' i' r' hr'
    refine fun column row => (hap _ _ r r' hr hr' ?_).not_contains
    cases f <;> cases f' <;> simp only [familyStart] <;>
      simp only [ne_eq, Prod.mk.injEq, not_and, reduceCtorEq, false_implies,
        forall_const] at hne <;> omega
  · rw [hrects, ← length_straddleExponents hd]
    cases f
    · simp [placedStraddles, hlen', counts, hE]
    · simp [placedStraddles, List.length_drop, hlen', counts, hE]
      omega
  · obtain ⟨-, hr, hx⟩ := hat f _ r hr
    have hy := (hin _ r hr).2
    rw [hx] at hy
    simp only [hE, straddleExponents, hd, ↓reduceIte] at hy
    rw [getElem?_flatMap_uniform _ _ _ hs hp, Option.some.injEq] at hy
    simp [← hy, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs,
      List.getElem?_eq_getElem hp]

end Allocated

namespace ZicclsmAdmitted

variable (adm : ZicclsmAdmitted)

/-- **The families the instance declares**: those with a record dimension. -/
def Declared (family : Family) : Prop := (adm.occupancy.records family).isSome

/-- **The live count $L$ of each family**, from the public census. -/
def liveCount (family : Family) : ℕ := (adm.census family).live

/-- **The placement is the allocator's**: the segment allocator, run on the layout's trace sheet
with its used native columns and on the Keccak and binary segments `pre` followed by the
declared families' straddle segments, returns the committed sheet bits and rectangles whose
per-family split is the placement. The verifier recomputes the placement this way
(`crates/binary-jolt-verifier/src/stages/link/binary/descriptor.rs:812`, segments appended at
line 605) and reads the straddle rectangles after the Keccak and binary ones
(`crates/binary-jolt-verifier/src/statement/straddle.rs::FamilyDescriptor::straddle_rectangles`,
lines 157-179). This link from the verifier's descriptor to `placement` is unproved here: it is not
a field of `ZicclsmAdmitted`, and the Rust spans of each capacity are taken to be
`dyadicRanges` of the rank count
(`crates/binary-jolt-arith/src/family/capacity.rs::spans`, lines 91-100). -/
def PlacementAllocated : Prop :=
  ∃ used pre rects,
    allocate adm.layout.logT used (pre ++
      (straddleExponents adm.layout.logT adm.layout.logKRam adm.ranks
          (fun f => (adm.occupancy.records f).isSome) .load ++
        straddleExponents adm.layout.logT adm.layout.logKRam adm.ranks
          (fun f => (adm.occupancy.records f).isSome) .store)) =
      some (adm.placement.logCommittedSheets, rects) ∧
    adm.placement.rects = placedStraddles
      (fun f => (straddleExponents adm.layout.logT adm.layout.logKRam adm.ranks
        (fun f => (adm.occupancy.records f).isSome) f).length) (rects.drop pre.length)

variable {adm}

/-- **The allocated placement is valid** (`ZicclsmPlacement.valid_of_allocate`). -/
theorem placement_valid (h : adm.PlacementAllocated) :
    adm.placement.Valid adm.ranks adm.layout.logT adm.layout.logKRam adm.Declared := by
  obtain ⟨_, _, _, ha, hr⟩ := h
  exact ZicclsmPlacement.valid_of_allocate ha hr

/-- A declared family has at most $R$ live records (`ZicclsmAdmitted.ranks_le`). -/
theorem liveCount_le_ranks {family : Family} (hd : adm.Declared family) :
    adm.liveCount family ≤ adm.ranks family := by
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hd
  exact (adm.ranks_le family m hm).1

variable {O : OracleBundle} {view : TableView adm.layout O} {d : O.Data}
  {records : Family → ℕ → Projected}

/-- **The decoded rows of the instance are the honest rows**: with the allocator's placement, the
committed sheets of the placement, records the writer can encode and committed cells that hold
the honest arrangement, every rank of a declared family decodes to its live record, or to the
blank row from the live count up (`decodedRows_eq_honest`). -/
theorem straddleRowsOf_eq_honest
    (hp : adm.PlacementAllocated)
    (hsheets : view.logCommittedSheets = adm.placement.logCommittedSheets)
    (hfit : ∀ family, adm.Declared family → ∀ g < adm.liveCount family,
      StraddleRecordFits adm.layout.logT adm.layout.logKRam family (records family g))
    (hcells : StraddleCellsHonest adm.placement adm.ranks adm.layout.logKRam adm.Declared
      adm.liveCount records view d)
    {family : Family} (hd : adm.Declared family) (g : ℕ) :
    adm.straddleRowsOf view d family g = straddleHonestRows adm.liveCount records family g :=
  decodedRows_eq_honest (placement_valid hp) hsheets (fun _ => liveCount_le_ranks) hfit hcells hd g

/-- **The honest rows meet the one-hot claim**: under the premises of
`straddleRowsOf_eq_honest` (records that fit are not needed), every digit of every live record
of a declared family sets at most one indicator. -/
theorem straddleDigitsOneHot_of_honest
    (hp : adm.PlacementAllocated)
    (hsheets : view.logCommittedSheets = adm.placement.logCommittedSheets)
    (hcells : StraddleCellsHonest adm.placement adm.ranks adm.layout.logKRam adm.Declared
      adm.liveCount records view d) :
    StraddleDigitsOneHot adm view d :=
  fun family m hm g _ => decodedOneHot_of_honest (placement_valid hp) hsheets
    (fun _ => liveCount_le_ranks) hcells (by rw [Declared, hm, Option.isSome_some]) g

end ZicclsmAdmitted

end BinaryJoltQed.Piop.Stages
