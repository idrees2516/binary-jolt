import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Link.AliasLaw

/-!
# The alias law of a family whose shape comes from its read plan

`AliasLaw.lean` proves the alias law of any endpoint shape, given that each candidate carry read
has an addend below its digit's radix. This file discharges that premise for the shape that a
read plan gives (`FamilyReadPlan.shape`). Every carry it lists is a digit of a scalar's addend.

## Main statements

* `FamilyReadPlan.addend_lt_of_mem_candidates`: a candidate carry read of the read plan's shape
  has an addend below its digit's radix.
* `PortedLayouts.aliasesShareLinearParts_of_readPlan`: the alias law of the read plan's shape,
  with only the head facts as a premise.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript

namespace FamilyReadPlan

variable {flavours ports : ℕ} (reads : FamilyReadPlan ports) (layouts : PortedLayouts ports)
  (words : Fin flavours → Fin ports → ℕ) (routes : Fin flavours → Fin ports → Bool)

/-- A chunk listed at index `u` of port `π` of the read plan's shape is the plan's chunk `u`. -/
theorem chunk_of_mem_zipIdx {π : Fin ports} {chunk : ChunkShape} {u : ℕ}
    (h : (chunk, u) ∈ ((reads.shape layouts words routes).chunks π).zipIdx) :
    chunk = reads.chunk layouts words π u := by
  rw [List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff] at h
  obtain ⟨_, h⟩ := h
  simp only [shape, List.getElem_map, List.getElem_range] at h
  exact h.symm

/-- **A candidate carry read of the read plan's shape has an addend below its digit's radix.**

How to read it. The carry read of digit `u` of port `π` with addend `addend` is a candidate.
Then `addend` is below $2^w$, for the width $w$ of that digit. The addend is a digit of a bound
or of the byte address.

`crates/binary-jolt-verifier/src/stages/link/pointer/scalar.rs::ScalarPlan::bounds` -/
theorem addend_lt_of_mem_candidates {places : List CyclePlace} {forms : ℕ} {flags : List ℕ}
    {cycleChunks : ℕ} {π u : ℕ} {generate : Bool} {addend : ℕ}
    (h : (EndpointKey.carry π u generate addend, some (PointerOf.base π, u)) ∈
      (reads.shape layouts words routes).candidates places forms flags cycleChunks) :
    addend < 2 ^ layouts.keyWidth (.carry π u generate addend) := by
  simp only [EndpointShape.candidates, List.mem_append, List.mem_map, List.mem_flatMap] at h
  rcases h with (((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨π', -, ⟨chunk, u'⟩, hc, k, hk, h⟩) |
    ⟨_, -, _, -, h⟩) | ⟨_, _, h⟩
  · simp at h
  · simp at h
  · simp only [Prod.mk.injEq, Option.some.injEq, PointerOf.base.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rw [layouts.keyWidth_carry π'.isLt]
    obtain rfl := reads.chunk_of_mem_zipIdx layouts words routes hc
    refine reads.addend_lt_of_mem_carries layouts words (generate := generate) ?_
    simp only [ChunkShape.keys, List.mem_append, List.mem_map] at hk
    rcases hk with ((⟨_, _, h⟩ | ⟨c, hc', h⟩) | ⟨_, _, h⟩) | h
    · cases h
    · simp only [EndpointKey.carry.injEq] at h
      obtain ⟨-, -, rfl, rfl⟩ := h
      exact hc'
    · cases h
    · split_ifs at h <;> simp at h
  · simp at h
  · simp at h

end FamilyReadPlan

namespace PortedLayouts

variable {laneBits recordBits flavours ports : ℕ} (layouts : PortedLayouts ports)
  (points : PortedPoints) (origin : ℕ)
  (headConstant : ℕ → ℕ → Bool → Bool → Bool) (headClass : ℕ → ℕ → Bool → Bool → Option ℕ)
  (words : Fin flavours → Fin ports → ℕ) (routes : Fin flavours → Fin ports → Bool)
  (selector : Fin flavours → Vertex recordBits → F128)
  (increment : Fin ports → Vertex laneBits → Vertex recordBits → F128)
  (indicator : PointerOf → ℕ → Vertex recordBits → ℕ → F128)
  (draws : Fin layouts.mirrorDraws → F128)

/-- **The alias law of a read plan's shape under Rust's tests.** With Rust's support and alias
tests, a skipped digit read has the zero linear part, and the reads of one group share theirs.

Why `heads` is there. The head tests are inputs here, so their facts are assumed.

`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::PortFamily::grouped` -/
theorem aliasesShareLinearParts_of_readPlan (reads : FamilyReadPlan ports)
    {places : List CyclePlace} {forms : ℕ} {flags : List ℕ} {cycleChunks : ℕ}
    (heads : layouts.HeadClassesRight points origin headConstant headClass) :
    AliasesShareLinearParts (layouts.supportEmpty headConstant) (layouts.aliasIndex headClass)
      ((reads.shape layouts words routes).candidates places forms flags cycleChunks)
      (layouts.keyLinear points origin words routes selector increment indicator draws) :=
  aliasesShareLinearParts_of_classes words routes selector increment indicator draws _ heads
    fun _ _ _ _ h => reads.addend_lt_of_mem_candidates layouts words routes h

end PortedLayouts

end BinaryJoltQed.Piop.Reduce.Ports.Ported
