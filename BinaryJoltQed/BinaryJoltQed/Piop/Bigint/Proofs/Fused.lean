import BinaryJoltQed.Piop.Bigint.Defs.Fused
import BinaryJoltQed.Piop.Bigint.Proofs.Rectangles
import BinaryJoltQed.Piop.Bigint.Proofs.Spans
import BinaryJoltQed.Piop.Integer.Records.Proofs.Spans
import BinaryJoltQed.Spec.Proofs.SlotBound

/-!
# The fused Xbigint record claims agree with the aligned-block ones

`Fused.lean` states the claims of Rust's fused path. Under the layout facts `PackedSpans` and
the segment facts `FusedSpans`, each fused claim has the value of the aligned-block claim of
`Spans.lean`. So the claims of either path hold exactly when the logical claims of
`Records.lean` hold.

The proof has two parts. Rust's sweep of the scales gives each rank span the equality weight of
its position, as `linear_claims` computes it. A segment's fused read splits into one read per
rectangle, and the padded weights vanish outside the covered offsets.

## Main statements

* `RecordReduction.fusedScale_eq`: the sweep gives each rank span the weight of its position.
* `RecordReduction.sum_fusedRead`: the fused reads of a claim add up to its aligned-block reads.
* `RecordReduction.fusedReadClaimsHold_iff`: the fused claims hold exactly when the logical
  claims hold.
* `RecordReduction.verifierReadClaimsHold_iff`: so do the claims of the path Rust takes.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Bigint

open Interactive Verifier.Transcript
open Integer (cubeWeight)
open Integer.Records (subPoint dyadicRanges dyadicExponents dyadicExponents_pairwise
  mem_dyadicExponents le_log2_of_mem_dyadicExponents dyadicExponents_two_pow)

/-! ## The sweep of the scales -/

/-- The sweep's entry `k` is the start weight times one factor per coordinate from `logs[k]` up
to `top`: $x_j$ at an earlier span's exponent, $1 + x_j$ elsewhere.

Why the premises: the exponents fall strictly and lie below `top`, as the set bits of a capacity
that is not a power of two lie below its rounded-up logarithm.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/pieces.rs::RecordPieces::new` -/
theorem scaleSweep_getD (x : ℕ → F128) : ∀ (logs : List ℕ) (top : ℕ) (pre : F128),
    logs.Pairwise (· > ·) → (∀ l ∈ logs, l < top) → ∀ (k : ℕ) (hk : k < logs.length),
      (scaleSweep x top pre logs).getD k 1 =
        pre * ∏ j ∈ Finset.Ico logs[k] top,
          (if j ≠ logs[k] ∧ j ∈ logs then x j else 1 + x j)
  | [], _, _, _, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | l :: ls, top, pre, sorted, below, k, hk => by
    have lTop := below l List.mem_cons_self
    have lsLt : ∀ m ∈ ls, m < l := fun m mem => (List.pairwise_cons.mp sorted).1 m mem
    have upper : ∀ m, ∀ j ∈ Finset.Ico (l + 1) top,
        (if j ≠ m ∧ j ∈ l :: ls then x j else 1 + x j) = 1 + x j := by
      intro m j mem
      have hj := (Finset.mem_Ico.mp mem).1
      refine ite_eq_right fun ⟨_, inList⟩ => ?_
      rcases List.mem_cons.mp inList with same | inRest
      · omega
      · have := lsLt j inRest
        omega
    cases k with
    | zero =>
      simp only [scaleSweep, List.getD_cons_zero, List.getElem_cons_zero]
      rw [Finset.prod_eq_prod_Ico_succ_bot lTop, Finset.prod_congr rfl (upper l),
        ite_eq_right fun h => h.1 rfl]
      ring
    | succ k =>
      have hk' : k < ls.length := by simpa using hk
      have mLt := lsLt ls[k] (List.getElem_mem hk')
      simp only [scaleSweep, List.getD_cons_succ, List.getElem_cons_succ]
      rw [scaleSweep_getD x ls l _ (List.pairwise_cons.mp sorted).2 lsLt k hk',
        ← Finset.prod_Ico_consecutive _ mLt.le lTop.le,
        Finset.prod_eq_prod_Ico_succ_bot lTop, Finset.prod_congr rfl (upper ls[k]),
        ite_eq_left ⟨mLt.ne', List.mem_cons_self⟩]
      have lower : ∀ j ∈ Finset.Ico ls[k] l,
          (if j ≠ ls[k] ∧ j ∈ l :: ls then x j else 1 + x j) =
            (if j ≠ ls[k] ∧ j ∈ ls then x j else 1 + x j) := by
        intro j mem
        have hj := (Finset.mem_Ico.mp mem).2
        have iff : j ∈ l :: ls ↔ j ∈ ls :=
          ⟨fun h => (List.mem_cons.mp h).resolve_left (by omega), List.mem_cons_of_mem l⟩
        simp only [iff]
      rw [Finset.prod_congr rfl lower]
      ring

/-- The sweep's product over the coordinates above a span is the equality weight of the span's
position. -/
private theorem prod_eq_cubeWeight {L : ℕ} (point : Fin L → F128) (c e : ℕ) :
    ∏ j ∈ Finset.Ico e L, (if j ≠ e ∧ j ∈ dyadicExponents c then
        (fun j => if h : j < L then point ⟨j, h⟩ else 0) j
      else 1 + (fun j => if h : j < L then point ⟨j, h⟩ else 0) j) =
      cubeWeight (subPoint point e (L - e)) (Integer.Records.dyadicStart c e / 2 ^ e) := by
  have shift : Integer.Records.dyadicStart c e / 2 ^ e = c / 2 ^ (e + 1) * 2 ^ 1 := by
    unfold Integer.Records.dyadicStart
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ e) 2, ← Nat.mul_assoc, Nat.pow_one,
      Nat.mul_div_cancel _ (Nat.two_pow_pos e)]
  rw [Finset.prod_Ico_eq_prod_range, cubeWeight, ← Fin.prod_univ_eq_prod_range, shift]
  refine Finset.prod_congr rfl fun t _ => ?_
  have inside : e + t.val < L := by omega
  simp only [subPoint, dite_eq_left inside, Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow,
    mem_dyadicExponents, CharTwo.sub_eq_add]
  rcases Nat.eq_zero_or_pos t.val with zero | pos
  · simp [zero]
  · have index : t.val - 1 + (e + 1) = e + t.val := by omega
    simp [index, show t.val ≠ 0 by omega, show 1 ≤ t.val by omega]

/-! ## Segment reads -/

/-- The padded weights read the claim's weights on the covered offsets of a span and nothing
elsewhere. -/
private theorem sum_paddedTable (table g : ℕ → F128) (first stop base width : ℕ) :
    ∑ index ∈ Finset.range width,
        paddedTable table first (max first base) (min stop (base + width)) base index * g index =
      ∑ x ∈ Finset.Ico (max first base - base) (min stop (base + width) - base),
        table (base + x - first) * g x := by
  symm
  apply Finset.sum_subset_zero_on_sdiff
  · intro x mem
    simp only [Finset.mem_Ico, Finset.mem_range] at mem ⊢
    omega
  · intro x mem
    simp only [Finset.mem_sdiff, Finset.mem_Ico, Finset.mem_range] at mem
    rw [paddedTable, ite_eq_right (by omega), zero_mul]
  · intro x mem
    simp only [Finset.mem_Ico] at mem
    rw [paddedTable, ite_eq_left (by omega)]

/-- Summing over whole segments sums over every index below their total. -/
private theorem sum_segments (F : ℕ → F128) (count : ℕ) :
    ∀ segments : ℕ,
      ∑ s ∈ Finset.range segments, ∑ k ∈ Finset.range count, F (s * count + k) =
        ∑ j ∈ Finset.range (segments * count), F j
  | 0 => by simp
  | segments + 1 => by
    rw [Finset.sum_range_succ, sum_segments F count segments, Nat.succ_mul,
      Finset.sum_range_add]

namespace RecordReduction

variable {O : OracleBundle} (R : RecordReduction O)

/-- **The sweep gives each rank span the equality weight of its position**: the scale of rank
span $k$, of size $2^l$ from rank $f$, is $\mathrm{eq}(\rho_{\ge l}, f / 2^l)$. This is the
scale that `linear_claims` computes with `eq_index`.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/pieces.rs::RecordPieces::new`,
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs::linear_claims` -/
theorem fusedScale_eq (point : Fin R.logRecords → F128) {k : ℕ} (hk : k < R.spanCount) :
    R.fusedScale point k =
      cubeWeight (subPoint point (R.rankSpan k).2 (R.logRecords - (R.rankSpan k).2))
        ((R.rankSpan k).1 / 2 ^ (R.rankSpan k).2) := by
  have hE : k < (dyadicExponents R.capacity).length := by
    simpa [spanCount, dyadicRanges] using hk
  unfold fusedScale fusedScales
  split_ifs with one
  · obtain ⟨e, he⟩ : ∃ e, dyadicExponents R.capacity = [e] :=
      List.length_eq_one_iff.mp (by simpa [spanCount, dyadicRanges] using one)
    have zero : k = 0 := by simpa [he] using hE
    subst zero
    have rank : R.rankSpan 0 = (Integer.Records.dyadicStart R.capacity e, e) := by
      simp [rankSpan, dyadicRanges, he]
    have total := Spec.rangeTotal R.capacity
    simp only [dyadicRanges, he, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero] at total
    have hL : R.logRecords - e = 0 := by
      show Full.clog2 R.capacity - e = 0
      rw [← total, Full.clog2_eq_clog, Nat.clog_pow 2 e (by norm_num), Nat.sub_self]
    rw [rank]
    dsimp only
    rw [hL]
    simp [cubeWeight]
  · have rank : R.rankSpan k = (Integer.Records.dyadicStart R.capacity
        (dyadicExponents R.capacity)[k], (dyadicExponents R.capacity)[k]) := by
      have hk' : k < (dyadicRanges R.capacity).length := hk
      unfold rankSpan
      rw [Nat.mod_eq_of_lt hk', List.getD_eq_getElem _ _ hk']
      simp only [dyadicRanges, List.getElem_map]
    have pos := R.capacity_pos
    have notPow : 2 ^ R.capacity.log2 ≠ R.capacity := by
      intro same
      apply one
      show (dyadicRanges R.capacity).length = 1
      rw [← same]
      simp [dyadicRanges, dyadicExponents_two_pow]
    have lt : 2 ^ R.capacity.log2 < R.capacity :=
      lt_of_le_of_ne (Nat.log2_self_le pos.ne') notPow
    have one_le := Nat.one_le_two_pow (n := R.capacity.log2)
    have sub : R.capacity - 1 ≠ 0 := by omega
    have le := (Nat.le_log2 sub).mpr (by omega : 2 ^ R.capacity.log2 ≤ R.capacity - 1)
    have top : R.capacity.log2 < R.logRecords := by
      show R.capacity.log2 < Full.clog2 R.capacity
      unfold Full.clog2 Full.bitWidth
      rw [ite_eq_right sub]
      omega
    rw [rank, scaleSweep_getD _ _ _ _ (dyadicExponents_pairwise _)
      (fun l mem => lt_of_le_of_lt (le_log2_of_mem_dyadicExponents mem) top) k hE, one_mul]
    exact prod_eq_cubeWeight point R.capacity _


/-- The aligned blocks of rectangle `j` read each covered offset of the rectangle once. -/
private theorem blocks_eq (data : O.Data) (point : Fin R.logRecords → F128) (first len : ℕ)
    (table : ℕ → F128) (j : Fin R.pointer.spans.length) :
    ((alignedBlocks (max first R.pointer.spans[j.1].offset - R.pointer.spans[j.1].offset)
        (min (min (first + len) R.indicatorCount)
          (R.pointer.spans[j.1].offset + 2 ^ R.pointer.spans[j.1].logWidth) -
          R.pointer.spans[j.1].offset)).map (R.blockRead data point table first j)).sum =
      ∑ x ∈ Finset.Ico (max first R.pointer.spans[j.1].offset - R.pointer.spans[j.1].offset)
        (min (min (first + len) R.indicatorCount)
          (R.pointer.spans[j.1].offset + 2 ^ R.pointer.spans[j.1].logWidth) -
          R.pointer.spans[j.1].offset),
        R.offsetRead data point table first j (R.pointer.spans[j.1].offset + x) :=
  sum_alignedBlocks
    (fun x => R.offsetRead data point table first j (R.pointer.spans[j.1].offset + x)) _ _

/-- **One rectangle's part of a fused read** is its aligned-block read: the scale and the low
equality weight are those of `linear_claims`, and the padding vanishes off the covered offsets.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family.rs::PlacedEq::span_at` -/
theorem fusedSpan_eq (facts : R.PackedSpans) (data : O.Data) (point : Fin R.logRecords → F128)
    (first len : ℕ) (table : ℕ → F128) (j : Fin R.pointer.spans.length) {k : ℕ}
    (hk : k < R.spanCount) (mod : j.1 % R.spanCount = k) :
    R.fusedScale point k * ∑ i ∈ Finset.range (2 ^ (R.rankSpan k).2),
        cubeWeight (subPoint point 0 (R.rankSpan k).2) i *
          ∑ index ∈ Finset.range (2 ^ R.pointer.spans[j.1].logWidth),
            paddedTable table first (max first R.pointer.spans[j.1].offset)
                (min (min (first + len) R.indicatorCount)
                  (R.pointer.spans[j.1].offset + 2 ^ R.pointer.spans[j.1].logWidth))
                R.pointer.spans[j.1].offset index *
              R.spanCell data R.pointer.spans[j.1] (R.pointer.spans[j.1].first + i)
                (R.pointer.spans[j.1].offset + index) =
      ∑ x ∈ Finset.Ico (max first R.pointer.spans[j.1].offset - R.pointer.spans[j.1].offset)
        (min (min (first + len) R.indicatorCount)
          (R.pointer.spans[j.1].offset + 2 ^ R.pointer.spans[j.1].logWidth) -
          R.pointer.spans[j.1].offset),
        R.offsetRead data point table first j (R.pointer.spans[j.1].offset + x) := by
  have rank : R.rankSpan k = R.rankSpan j.1 := by
    unfold rankSpan
    unfold spanCount at hk mod
    rw [Nat.mod_eq_of_lt hk, mod]
  rw [R.fusedScale_eq point hk, rank, facts.rank_span j]
  simp only [offsetRead, facts.rank_span j, sum_paddedTable, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
  rw [facts.rank_span j]
  dsimp only
  ring

/-- **A segment's fused read is the sum of its rectangles' aligned-block reads**, each written
as a sum over the rectangle's covered offsets.

Why the premises: `PackedSpans` pairs each rectangle with its rank span, and `FusedSpans` gives
the segment's rectangles the offset span of its first one.
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs::fused_claims` -/
theorem fusedRead_eq (facts : R.PackedSpans) (fused : R.FusedSpans) (data : O.Data)
    (point : Fin R.logRecords → F128) (first len : ℕ) (table : ℕ → F128) (segment : ℕ) :
    R.fusedRead data point first len table segment =
      ∑ k ∈ Finset.range R.spanCount,
        if h : segment * R.spanCount + k < R.pointer.spans.length then
          ∑ x ∈ Finset.Ico (max first R.pointer.spans[segment * R.spanCount + k].offset -
              R.pointer.spans[segment * R.spanCount + k].offset)
            (min (min (first + len) R.indicatorCount)
              (R.pointer.spans[segment * R.spanCount + k].offset +
                2 ^ R.pointer.spans[segment * R.spanCount + k].logWidth) -
              R.pointer.spans[segment * R.spanCount + k].offset),
            R.offsetRead data point table first ⟨_, h⟩
              (R.pointer.spans[segment * R.spanCount + k].offset + x)
        else 0 := by
  unfold fusedRead
  by_cases head : segment * R.spanCount < R.pointer.spans.length
  · rw [dite_eq_left head]
    dsimp only
    have same : ∀ k (hk : k < R.spanCount) (h : segment * R.spanCount + k <
        R.pointer.spans.length),
        R.pointer.spans[segment * R.spanCount].offset =
            R.pointer.spans[segment * R.spanCount + k].offset ∧
          R.pointer.spans[segment * R.spanCount].logWidth =
            R.pointer.spans[segment * R.spanCount + k].logWidth := by
      intro k hk h
      have pos : 0 < R.spanCount := by omega
      refine fused.sameSegment _ _ head h ?_
      rw [Nat.mul_div_cancel _ pos, Nat.add_comm, Nat.add_mul_div_right _ _ pos,
        Nat.div_eq_of_lt hk, Nat.zero_add]
    split_ifs with lt
    · refine Finset.sum_congr rfl fun k mem => ?_
      have hk := Finset.mem_range.mp mem
      by_cases h : segment * R.spanCount + k < R.pointer.spans.length
      · rw [dite_eq_left h, dite_eq_left h]
        obtain ⟨offset, width⟩ := same k hk h
        rw [offset, width]
        exact R.fusedSpan_eq facts data point first len table ⟨_, h⟩ hk
          (Nat.mul_add_mod_of_lt hk)
      · rw [dite_eq_right h, dite_eq_right h]
    · refine (Finset.sum_eq_zero fun k mem => ?_).symm
      have hk := Finset.mem_range.mp mem
      by_cases h : segment * R.spanCount + k < R.pointer.spans.length
      · rw [dite_eq_left h]
        obtain ⟨offset, width⟩ := same k hk h
        rw [offset, width] at lt
        rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]
      · rw [dite_eq_right h]
  · rw [dite_eq_right head]
    refine (Finset.sum_eq_zero fun k _ => dite_eq_right fun h => head ?_).symm
    omega

/-- **The fused reads of a claim add up to its aligned-block reads**.

Why the premises: `PackedSpans` pairs each rectangle with its rank span. `FusedSpans` gives the
rectangles of a segment one offset span, so the segment's padded weights fit each of them.
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs::fused_claims` -/
theorem sum_fusedRead (facts : R.PackedSpans) (fused : R.FusedSpans) (data : O.Data)
    (point : Fin R.logRecords → F128) (first len : ℕ) (table : ℕ → F128) :
    ∑ segment ∈ Finset.range (R.pointer.spans.length / R.spanCount),
        R.fusedRead data point first len table segment =
      R.packedRead data point first len table := by
  simp only [R.fusedRead_eq facts fused]
  refine (sum_segments (fun j => if h : j < R.pointer.spans.length then
      ∑ x ∈ Finset.Ico (max first R.pointer.spans[j].offset - R.pointer.spans[j].offset)
        (min (min (first + len) R.indicatorCount)
          (R.pointer.spans[j].offset + 2 ^ R.pointer.spans[j].logWidth) -
          R.pointer.spans[j].offset),
        R.offsetRead data point table first ⟨j, h⟩ (R.pointer.spans[j].offset + x)
      else 0) R.spanCount _).trans ?_
  rw [Nat.div_mul_cancel fused.segments, Finset.sum_range]
  unfold packedRead
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dite_eq_left j.2]
  exact (R.blocks_eq data point first len table j).symm

/-- **The fused claims hold exactly when the logical claims hold**.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record/terminal.rs::bigint_claims_with` -/
theorem fusedReadClaimsHold_iff (facts : R.PackedSpans) (fused : R.FusedSpans) (data : O.Data)
    (cycle : Fin R.logT → F128) (draws : Fin R.mirrorCount → F128)
    (point : Fin R.logRecords → F128) (values : Fin R.outputCount → F128) :
    R.FusedReadClaimsHold data cycle draws point values ↔
      R.ReadClaimsHold data cycle draws point values := by
  rw [← R.packedReadClaimsHold_iff facts]
  simp only [FusedReadClaimsHold, FusedClaimHolds, PackedReadClaimsHold, PackedClaimHolds,
    R.sum_fusedRead facts fused]

/-- **Whichever path Rust takes, its claims hold exactly when the logical claims hold**.

How to read it: `VerifierReadClaimsHold` is the fused claims when every offset span fits one
table window, and the aligned-block claims otherwise.
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs::linear_claims` -/
theorem verifierReadClaimsHold_iff (facts : R.PackedSpans) (fused : R.FusedSpans)
    (data : O.Data) (cycle : Fin R.logT → F128) (draws : Fin R.mirrorCount → F128)
    (point : Fin R.logRecords → F128) (values : Fin R.outputCount → F128) :
    R.VerifierReadClaimsHold data cycle draws point values ↔
      R.ReadClaimsHold data cycle draws point values := by
  unfold VerifierReadClaimsHold
  split_ifs
  · exact R.fusedReadClaimsHold_iff facts fused data cycle draws point values
  · exact R.packedReadClaimsHold_iff facts data cycle draws point values

end RecordReduction

end BinaryJoltQed.Piop.Bigint
