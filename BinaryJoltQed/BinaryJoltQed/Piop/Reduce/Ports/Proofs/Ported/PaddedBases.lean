import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.ReadPlan

/-!
# The endpoint and the family agree on which bases have a padding read

Rust decides twice whether port $\pi$ reads its padding claim $G_\pi$. The member planner asks
whether the family test lists a padding block (`PointerSegments.padded`). The endpoint asks
whether its walk of the blocks reads any (`PointerSegments.endpointPadded`). This file proves
that the two agree for each of the three base kinds, when the blocks cover the columns
(`PointerSegments.covers`). The family checks that cover when it is built.

## Main statements

* `PointerSegments.endpointPadded_packed`: a packed base, with no premise.
* `PointerSegments.endpointPadded_selected`: a selected base, under the cover check.
* `PointerSegments.endpointPadded_bySegment`: a base read by segment, with no premise.
* `PointerSegments.endpointPadded_eq_padded`: any base, under the cover check.
* `FamilyReadPlan.padded_eq_endpointPadded`: the read plan's padded ports are the endpoint's.
-/

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

namespace PointerSegments

variable {layout : BaseLayout} {g : PointerSegments}

/-- Consecutive nonempty blocks end no earlier than they start. -/
theorem le_of_blocksEnd {column stop : ℕ} {blocks : List PointerSegment}
    (h : blocksEnd column blocks = some stop) : column ≤ stop := by
  induction blocks generalizing column with
  | nil => simp only [blocksEnd, Option.some.injEq] at h; omega
  | cons b bs ih =>
    simp only [blocksEnd] at h
    split_ifs at h with hb
    exact hb.1 ▸ (Nat.le_of_lt hb.2).trans (ih h)

/-- **Consecutive digit ranges cover their interval.** Every column from the first start to the
last end lies in some digit's range. -/
theorem exists_chunk_of_packedChunksEnd {column stop p : ℕ} {chunks : List ColumnRange}
    {widths : List ℕ} (h : packedChunksEnd column chunks widths = some stop)
    (hlo : column ≤ p) (hhi : p < stop) : ∃ c ∈ chunks, c.start ≤ p ∧ p < c.stop := by
  induction chunks generalizing column widths with
  | nil =>
    cases widths with
    | nil => simp only [packedChunksEnd, Option.some.injEq] at h; omega
    | cons _ _ => simp [packedChunksEnd] at h
  | cons r rs ih =>
    cases widths with
    | nil => simp [packedChunksEnd] at h
    | cons w ws =>
      simp only [packedChunksEnd] at h
      split_ifs at h with hr
      by_cases hp : p < r.stop
      · exact ⟨r, List.mem_cons_self .., hr.1 ▸ hlo, hp⟩
      · obtain ⟨c, hc, hc'⟩ := ih h (Nat.le_of_not_lt hp)
        exact ⟨c, List.mem_cons_of_mem _ hc, hc'⟩

/-- **A packed base's first block holds a padding indicator.** It starts the packed interval,
and the digit holding that column meets it. -/
theorem padded_of_packedStart {start : ℕ} (h : packedStart layout g = some start)
    (hne : g.blocks ≠ []) : padded layout.affine g = true := by
  unfold packedStart at h
  split_ifs at h with haff
  rcases hc : g.chunks with _ | ⟨c, cs⟩
  · simp [hc] at h
  rw [hc] at h
  simp only at h
  rcases he : packedChunksEnd c.start (c :: cs) layout.chunkColumns with _ | stop
  · simp [he] at h
  simp only [he] at h
  split_ifs at h with haux hblocks
  rcases hb : g.blocks with _ | ⟨b, bs⟩
  · exact absurd hb hne
  rw [hb] at hblocks
  simp only [blocksEnd] at hblocks
  split_ifs at hblocks with hb0
  have hstop := le_of_blocksEnd hblocks
  obtain ⟨d, hd, hlo, hhi⟩ :=
    exists_chunk_of_packedChunksEnd he (le_refl c.start) (by omega)
  have haff' : layout.affine = true := by simpa using haff
  unfold padded
  rw [hb, List.any_eq_true]
  refine ⟨b, List.mem_cons_self .., ?_⟩
  unfold padsBlock
  rw [hc, haff', List.any_eq_true]
  refine ⟨d, hd, ?_⟩
  simp only [ColumnRange.nonempty, ite_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- **A packed base: the endpoint reads every block, and some block pads.** No premise: the
packing is itself the first case of the cover check.

`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::padding_blocks` -/
theorem endpointPadded_packed (h : kind layout g = .packed) :
    endpointPadded layout g = padded layout.affine g := by
  have hp : ∃ start, packedStart layout g = some start := by
    unfold kind at h
    split_ifs at h with h1 h2
    exact Option.isSome_iff_exists.mp h2
  obtain ⟨start, hp⟩ := hp
  unfold endpointPadded
  rw [h]
  rcases hb : g.blocks with _ | ⟨b, bs⟩
  · simp [padded, hb]
  · rw [padded_of_packedStart hp (by simp [hb])]
    rfl

/-- **A base read by segment: the endpoint reads a block exactly when the family lists one.**
Each listed block is itself a block of its own segment. -/
theorem endpointPadded_bySegment (h : kind layout g = .bySegment) :
    endpointPadded layout g = padded layout.affine g := by
  unfold endpointPadded padded paddingBlocks
  rw [h]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨_, _, p, ⟨hp, hpad⟩, _⟩
    exact ⟨p, hp, hpad⟩
  · rintro ⟨b, hb, hpad⟩
    exact ⟨b, hb, b, ⟨hb, hpad⟩, rfl⟩

/-- **The selected scan's test on one digit is the family's.** The block meets the digit's
range, and on a stored base it holds the range's first column. -/
theorem selects_iff_pads (affine : Bool) (c : ColumnRange) (b : PointerSegment) :
    (decide (max c.start b.columns.start < min c.stop b.columns.stop) &&
      (affine || decide (max c.start b.columns.start = c.start))) =
    (if affine then
      b.columns.nonempty && decide (c.start < b.columns.stop) &&
        decide (b.columns.start < c.stop) && c.nonempty
    else c.nonempty && decide (b.columns.start ≤ c.start) &&
      decide (c.start < b.columns.stop)) := by
  apply Bool.eq_iff_iff.mpr
  cases affine <;> simp [ColumnRange.nonempty] <;> omega

/-- Under the cover check, a base that is not packed pairs every committed range with a layout
digit. -/
theorem length_chunks (hc : covers layout g = true) (hp : packedStart layout g = none) :
    g.chunks.length = layout.chunkColumns.length := by
  simp only [covers, hp, Option.isSome_none, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hc
  rw [← hc.1.1.1, List.length_map]

/-- A test on the first components of a zip is the test on the first list, when the second
list is no shorter. -/
theorem any_zip_fst {α β : Type} (F : α → Bool) :
    ∀ (l : List α) (m : List β), l.length ≤ m.length →
      ((l.zip m).any fun p => F p.1) = l.any F
  | [], _, _ => rfl
  | _ :: _, [], h => by simp at h
  | a :: l, _ :: m, h => by
    simp only [List.zip_cons_cons, List.any_cons]
    rw [any_zip_fst F l m (by simpa using h)]

/-- **A selected base: the scan marks a block exactly when the family lists one.**

Why `hc` is there: the scan pairs committed ranges with layout digits. The cover check makes
the two lists the same length, so the pairing drops no range.

`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::BlockRuns::new` -/
theorem endpointPadded_selected (hc : covers layout g = true) (h : kind layout g = .selected) :
    endpointPadded layout g = padded layout.affine g := by
  have hp : packedStart layout g = none := by
    unfold kind at h
    split_ifs at h with h1 h2
    simpa using h2
  have hlen := length_chunks hc hp
  unfold endpointPadded padded
  rw [h]
  dsimp only
  congr 1
  funext b
  unfold selectsBlock padsBlock
  refine (any_zip_fst (fun c => decide (max c.start b.columns.start < min c.stop b.columns.stop)
    && (layout.affine || decide (max c.start b.columns.start = c.start))) _ _ hlen.le).trans ?_
  congr 1
  funext c
  exact selects_iff_pads layout.affine c b

/-- **The endpoint reads $G_\pi$ exactly when the family lists a padding block**, for every
base kind, when the blocks cover the columns.

Why `hc` is there: the family rejects a base whose blocks fail the cover check, and the selected
case needs it.

`crates/binary-jolt-verifier/src/stages/reduce/ports/family.rs::PortFamily::check` -/
theorem endpointPadded_eq_padded (hc : covers layout g = true) :
    endpointPadded layout g = padded layout.affine g := by
  cases hk : kind layout g
  · exact endpointPadded_packed hk
  · exact endpointPadded_selected hc hk
  · exact endpointPadded_bySegment hk

end PointerSegments

/-- **The read plan's padded ports are the endpoint's.** For a ported family, port `π` is padded
in the read plan exactly when the endpoint reads $G_\pi$.

Why `hc` is there: the family checks that the blocks of each base cover its columns.

`crates/binary-jolt-verifier/src/stages/reduce/ports/family.rs::PortFamily::check`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::grouped` -/
theorem FamilyReadPlan.padded_eq_endpointPadded {ports : ℕ} (reads : FamilyReadPlan ports)
    (layouts : PortedLayouts ports) (π : Fin ports)
    (hc : (reads.segments π).covers (layouts.baseLayout π) = true) :
    reads.padded π = (reads.segments π).endpointPadded (layouts.baseLayout π) :=
  ((reads.segments π).endpointPadded_eq_padded hc).symm

end BinaryJoltQed.Piop.Reduce.Ports.Ported
