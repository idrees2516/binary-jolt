import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.Descriptor
import BinaryJoltQed.Piop.Memory.Read.Defs.Epoch1

/-!
# The increment summand of a descriptor sums to the family's true increment

The bridge's increment claim $c_{\Delta,P}$ of a ported family is `FamilyReads.incrementPart`:
the `RamPost` weights on the committed increments. The write member checks it against the cube
sum of the summand $\sum_{(f,\pi)} s_f\,[\ell < n_{f,\pi}]\,\Delta_\pi\,\omega_{{\rm Out},\pi}$.
This file proves the two agree when the descriptor's tables follow the family's records.

## Main definitions

* `PortedDescriptor.IncrementLaws`: the tables follow the records.

## Main statements

* `PortedDescriptor.cubeSum_incrementSummand`, `PortedDescriptor.cubeSum_incrementMember`:
  under the laws, the cube sum of the increment summand is `FamilyReads.incrementPart`.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript MvPolynomial
open Memory.Read.Epoch1 (FamilyReads pointWeight laneWeights)
open BinaryJoltQed.Piop.Ports.Epoch1 (incrementSum laneSum)
open Straddle (wordBits)

variable {O : OracleBundle} {S : Type} {lanes records : ℕ}

/-! ### Sums over the grid -/

/-- The index of a Boolean point is its index under Mathlib's tuple encoding. -/
theorem vertexIndex_eq {n : ℕ} (vertex : Vertex n) :
    vertexIndex vertex = (finFunctionFinEquiv vertex : ℕ) := by
  simp [vertexIndex]

/-- A sum over Boolean points of a function of their index is a sum over the indices. -/
theorem sum_vertexIndex {M : Type} [AddCommMonoid M] {n : ℕ} (F : ℕ → M) :
    ∑ vertex : Vertex n, F (vertexIndex vertex) = ∑ k : Fin (2 ^ n), F k :=
  Fintype.sum_equiv finFunctionFinEquiv _ _ fun vertex => by rw [vertexIndex_eq]

/-- A sum over `Fin N` that is zero from `n` on is a sum over `Fin n`. -/
theorem sum_fin_dite {M : Type} [AddCommMonoid M] {n N : ℕ} (le : n ≤ N) (G : Fin n → M) :
    ∑ k : Fin N, (if h : (k : ℕ) < n then G ⟨k, h⟩ else 0) = ∑ r : Fin n, G r := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if h : k < n then G ⟨k, h⟩ else 0) N,
    ← Finset.sum_subset (Finset.range_subset_range.mpr le), Finset.sum_range]
  · simp
  · intro k _ outside
    simp_all

/-- A sum over Boolean points that is zero from index `n` on is a sum over `Fin n`. -/
theorem sum_vertex_dite {M : Type} [AddCommMonoid M] {n m : ℕ} (le : n ≤ 2 ^ m)
    (G : Fin n → M) :
    ∑ vertex : Vertex m, (if h : vertexIndex vertex < n then G ⟨_, h⟩ else 0) =
      ∑ r : Fin n, G r := by
  rw [sum_vertexIndex (fun k => if h : k < n then G ⟨k, h⟩ else 0), sum_fin_dite le]

/-- A sum over Boolean points masked below `n` is a sum over the first `n` indices. -/
theorem sum_vertex_ite {M : Type} [AddCommMonoid M] {n m : ℕ} (le : n ≤ 2 ^ m) (H : ℕ → M) :
    ∑ vertex : Vertex m, (if vertexIndex vertex < n then H (vertexIndex vertex) else 0) =
      ∑ lane ∈ Finset.range n, H lane := by
  rw [sum_vertexIndex (fun k => if k < n then H k else 0), Finset.sum_range]
  simpa [dite_eq_ite] using sum_fin_dite le (fun r : Fin n => H r)

/-- **Splitting a grid point** into its lane and record parts is a bijection. -/
def gridEquiv : Vertex (lanes + records) ≃ Vertex lanes × Vertex records where
  toFun vertex := (lanePart vertex, recordPart vertex)
  invFun parts := Fin.append parts.1 parts.2
  left_inv vertex := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;>
      simp [lanePart, recordPart, Fin.append_left, Fin.append_right]
  right_inv parts := by
    ext i <;> simp [lanePart, recordPart, Fin.append_left, Fin.append_right]

/-- A grid sum is a sum over records of a sum over lanes. -/
theorem sum_grid {M : Type} [AddCommMonoid M] (F : Vertex lanes → Vertex records → M) :
    ∑ vertex : Vertex (lanes + records), F (lanePart vertex) (recordPart vertex) =
      ∑ record, ∑ lane, F lane record := by
  refine (Fintype.sum_equiv gridEquiv _ (fun parts => F parts.1 parts.2) fun _ => rfl).trans ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]

/-- At a grid point, a grid column takes the table's value. -/
theorem eval_gridColumn (table : Vertex lanes → Vertex records → F128)
    (vertex : Vertex (lanes + records)) :
    eval (vertexPoint vertex) (gridColumn table) = table (lanePart vertex) (recordPart vertex) :=
  eval_column _ vertex

/-! ### The laws -/

namespace PortedDescriptor

variable (descriptor : PortedDescriptor O S)

/-- **The tables of a descriptor follow a family's records.** Read `reads` as the family's
records and endpoints, `p` as the bridge's bit point, and `flavourOf r` as the flavour of record
`r`.

Why each law is there:
* `fits`: every record has a row of the record cube.
* `selector`: the selectors are one-hot on records, and zero on padding rows.
* `ports_le`, `words`: the selected flavour's word counts are the record's port word counts.
* `lanes`: every word count fits the lane cube.
* `increment`: the increment column is the record's increment at the bit point.
* `unrouted`: a port with no output view has no increment.
* `out`: the pushed output weight is the family's `RamPost` weight. -/
structure IncrementLaws (statement : S) (data : O.Data) (reads : FamilyReads)
    (p : Fin 6 → F128) (flavourOf : Fin reads.records.length → Fin descriptor.flavours) :
    Prop where
  fits : reads.records.length ≤ 2 ^ descriptor.recordBits
  selector : ∀ f record, descriptor.selector data f record =
    if h : vertexIndex record < reads.records.length then
      (if flavourOf ⟨_, h⟩ = f then 1 else 0) else 0
  ports_le : ∀ r : Fin reads.records.length, reads.records[r].accesses.length ≤ descriptor.ports
  words : ∀ (r : Fin reads.records.length) (π : Fin descriptor.ports),
    descriptor.words (flavourOf r) π =
      if h : (π : ℕ) < reads.records[r].accesses.length then
        reads.records[r].accesses[(π : ℕ)].words else 0
  lanes : ∀ f π, descriptor.words f π ≤ 2 ^ descriptor.laneBits
  increment : ∀ record (h : vertexIndex record < reads.records.length) (π : Fin descriptor.ports)
    (hπ : (π : ℕ) < (reads.records[vertexIndex record]'h).accesses.length) lane,
    descriptor.increment data π lane record = ∑ z ∈ Finset.range 64, pointWeight p z *
      wordBits ((reads.records[vertexIndex record]'h).accesses[(π : ℕ)].increment
        (vertexIndex lane)) z
  unrouted : ∀ (r : Fin reads.records.length) (π : Fin descriptor.ports)
    (hπ : (π : ℕ) < reads.records[r].accesses.length) lane,
    descriptor.routes (flavourOf r) π = false →
      lane < reads.records[r].accesses[(π : ℕ)].words →
        reads.records[r].accesses[(π : ℕ)].increment lane = 0
  out : ∀ π lane record, descriptor.outWeight statement π lane record =
    reads.incrementWeight (vertexIndex record) π (vertexIndex lane)

end PortedDescriptor

/-! ### The agreement -/

/-- **The increment value of one record lane**: its `RamPost` weight times its increment at the
bit point. -/
def laneValue (reads : FamilyReads) (p : Fin 6 → F128) (r : Fin reads.records.length)
    (port : Fin reads.records[r].accesses.length) (lane : ℕ) : F128 :=
  reads.incrementWeight r port lane * ∑ z ∈ Finset.range 64, pointWeight p z *
    wordBits (reads.records[r].accesses[port].increment lane) z

/-- The increment part is the sum of the lane values over records, ports and lanes. -/
theorem incrementPart_eq_laneValue (reads : FamilyReads) (p : Fin 6 → F128) :
    reads.incrementPart p = ∑ r : Fin reads.records.length,
      ∑ port : Fin reads.records[r].accesses.length,
        ∑ lane ∈ Finset.range reads.records[r].accesses[port].words, laneValue reads p r port lane := by
  simp only [FamilyReads.incrementPart, incrementSum, laneSum, laneWeights, laneValue,
    Finset.mul_sum, mul_assoc]

namespace PortedDescriptor

variable (descriptor : PortedDescriptor O S)

/-- The value of one term of the increment summand at a grid point. -/
def termValue (statement : S) (data : O.Data) (f : Fin descriptor.flavours)
    (π : Fin descriptor.ports) (lane : Vertex descriptor.laneBits)
    (record : Vertex descriptor.recordBits) : F128 :=
  if descriptor.routes f π then
    descriptor.selector data f record *
      laneMask (descriptor.words f π) (descriptor.increment data π) lane record *
      descriptor.outWeight statement π lane record
  else 0

/-- The cube sum of the increment summand is the sum of the term values over records and lanes. -/
theorem cubeSum_eq_termValue (statement : S) (data : O.Data) :
    Hosted.cubeSum (descriptor.incrementSummand statement data) =
      ∑ record, ∑ lane, ∑ f, ∑ π, descriptor.termValue statement data f π lane record := by
  rw [cube_eval, ← sum_grid (fun lane record =>
    ∑ f, ∑ π, descriptor.termValue statement data f π lane record)]
  refine Finset.sum_congr rfl fun vertex _ => ?_
  simp only [incrementSummand, incrementTerm, termValue, map_sum]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun π _ => ?_
  split_ifs
  · simp only [map_mul, eval_gridColumn, selectorTable]
  · simp

variable {descriptor} {statement : S} {data : O.Data} {reads : FamilyReads} {p : Fin 6 → F128}
  {flavourOf : Fin reads.records.length → Fin descriptor.flavours}

/-- **The selector picks the record's flavour**: summed over flavours, a term keeps only the
record's own flavour, and vanishes on a padding row. -/
theorem sum_flavour_termValue
    (laws : descriptor.IncrementLaws statement data reads p flavourOf) (π : Fin descriptor.ports)
    (lane : Vertex descriptor.laneBits) (record : Vertex descriptor.recordBits) :
    ∑ f, descriptor.termValue statement data f π lane record =
      if h : vertexIndex record < reads.records.length then
        (if descriptor.routes (flavourOf ⟨_, h⟩) π then
          laneMask (descriptor.words (flavourOf ⟨_, h⟩) π) (descriptor.increment data π) lane record *
            descriptor.outWeight statement π lane record
        else 0)
      else 0 := by
  simp only [termValue, laws.selector]
  by_cases h : vertexIndex record < reads.records.length
  · simp only [h, ↓reduceDIte]
    rw [Finset.sum_eq_single (flavourOf ⟨_, h⟩)]
    · simp
    · intro f _ other
      simp [Ne.symm other]
    · simp
  · simp [h]

/-- **One port of one record**: summed over lanes, the masked term is the sum of the lane values
of the port, and zero for a port the record does not have. -/
theorem sum_lane_port
    (laws : descriptor.IncrementLaws statement data reads p flavourOf)
    (record : Vertex descriptor.recordBits) (h : vertexIndex record < reads.records.length)
    (π : Fin descriptor.ports) :
    ∑ lane, (if descriptor.routes (flavourOf ⟨_, h⟩) π then
        laneMask (descriptor.words (flavourOf ⟨_, h⟩) π) (descriptor.increment data π) lane record *
          descriptor.outWeight statement π lane record else 0) =
      if hπ : (π : ℕ) < (reads.records[vertexIndex record]'h).accesses.length then
        ∑ lane ∈ Finset.range ((reads.records[vertexIndex record]'h).accesses[(π : ℕ)]).words,
          laneValue reads p ⟨_, h⟩ ⟨_, hπ⟩ lane
      else 0 := by
  by_cases hπ : (π : ℕ) < (reads.records[vertexIndex record]'h).accesses.length
  · have words : descriptor.words (flavourOf ⟨_, h⟩) π =
        (reads.records[vertexIndex record]'h).accesses[(π : ℕ)].words := by
      rw [laws.words]
      simp [hπ]
    simp only [hπ, ↓reduceDIte]
    rw [← sum_vertex_ite (words ▸ laws.lanes (flavourOf ⟨_, h⟩) π)]
    refine Finset.sum_congr rfl fun lane _ => ?_
    simp only [laneMask]
    rw [words]
    by_cases inside :
        vertexIndex lane < (reads.records[vertexIndex record]'h).accesses[(π : ℕ)].words
    · simp only [inside, ↓reduceIte]
      by_cases routed : descriptor.routes (flavourOf ⟨_, h⟩) π
      · simp only [routed, ↓reduceIte]
        rw [laws.increment record h π hπ lane, laws.out]
        exact mul_comm _ _
      · have zero := laws.unrouted ⟨_, h⟩ π hπ _ (by simpa using routed) inside
        simp only [routed, Bool.false_eq_true, ↓reduceIte]
        have zero' : (reads.records[(⟨vertexIndex record, h⟩ : Fin reads.records.length)]).accesses[
            (⟨(π : ℕ), hπ⟩ : Fin (reads.records[vertexIndex record]'h).accesses.length)].increment
              (vertexIndex lane) = 0 := zero
        simp only [laneValue]
        rw [zero']
        simp [wordBits, Straddle.boolF]
    · simp only [inside, ↓reduceIte]
      simp
  · have zero : descriptor.words (flavourOf ⟨_, h⟩) π = 0 := by
      rw [laws.words]
      simp [hπ]
    simp only [hπ, ↓reduceDIte]
    refine Finset.sum_eq_zero fun lane _ => ?_
    simp [laneMask, zero]

/-- **The increment summand sums to the family's true increment.** Under the descriptor laws,
the cube sum of $\sum_{(f,\pi)} s_f\,[\ell < n_{f,\pi}]\,\Delta_\pi\,\omega_{{\rm Out},\pi}$ is
`FamilyReads.incrementPart`, the `RamPost` weights on the committed increments.

This gives the premise `trueIncrement` of `PortInventory.holds_checked_of_ports` for a family
built by `PortedFamily.ofDescriptor`, through `PortInventory.trueIncrement_of_descriptors`.

`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::plan_write` -/
theorem cubeSum_incrementSummand
    (laws : descriptor.IncrementLaws statement data reads p flavourOf) :
    Hosted.cubeSum (descriptor.incrementSummand statement data) = reads.incrementPart p := by
  rw [cubeSum_eq_termValue, incrementPart_eq_laneValue, ← sum_vertex_dite laws.fits]
  refine Finset.sum_congr rfl fun record _ => ?_
  have swap : ∀ lane, ∑ f, ∑ π, descriptor.termValue statement data f π lane record =
      ∑ π, ∑ f, descriptor.termValue statement data f π lane record := fun _ => Finset.sum_comm
  simp only [swap, sum_flavour_termValue laws]
  by_cases h : vertexIndex record < reads.records.length
  · simp only [h, ↓reduceDIte]
    rw [Finset.sum_comm]
    simp only [sum_lane_port laws record h]
    exact sum_fin_dite (M := F128) (laws.ports_le ⟨_, h⟩) fun port =>
      ∑ lane ∈ Finset.range ((reads.records[vertexIndex record]'h).accesses[(port : ℕ)]).words,
        laneValue reads p ⟨_, h⟩ port lane
  · simp [h]

/-- **The increment member sums to the family's true increment.** A ported family whose
increment member is `PortedDescriptor.incrementMember` meets the premise `trueIncrement` of the
port exit whenever the descriptor laws hold for its reads at the bridge's point. -/
theorem cubeSum_incrementMember (degrees : Fin (descriptor.laneBits + descriptor.recordBits) → ℕ)
    (positive : ∀ round, 0 < degrees round) (fits : descriptor.IncrementFits degrees)
    (first : ℕ)
    (laws : descriptor.IncrementLaws statement data reads p flavourOf) :
    Hosted.cubeSum ((descriptor.incrementMember degrees positive fits first statement).summand data) =
      reads.incrementPart p :=
  cubeSum_incrementSummand laws

end PortedDescriptor

end BinaryJoltQed.Piop.Reduce.Ports.Ported
