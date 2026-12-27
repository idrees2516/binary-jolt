import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.EndpointReaders

/-!
# A key's read is its geometry column

`PortedGeometry.ofLayouts` sends one field per group of the endpoint plan: the linear part of the
group's first key on the committed indicator columns. A reader adds its key's public constant.
This file proves three facts about these reads.

* On any indicator columns, a key's linear part plus its constant is the column that the
  geometry gives for it (`PortedLayouts.keyRead_cycle_value` and its siblings).
* The sent fields are the groups' linear parts, in order (`ofLayouts_fieldValues`).
* The plan lists every read that the formulas use: the law `PortedPlan.ListsReads`.

## Main definitions

* `PortedRecords.pointerValue`: the value of a pointer on a record.
* `PortedPlan.candidateReads`: the candidate reads of a family's plan.
* `PortedPlan.ListsReads`: the plan lists every read the formulas use.
* `PortedPlan.DirectHeadsLaneFree`: a head entry that is a direct read carries nothing.

## Main statements

* `PortedRecords.digitReadOf_value_indicator`: a digit read on honest indicators is its weight
  on the record's digit.
* `PortedLayouts.keyRead_eq_digitValue`: on any indicator columns, a digit key reads its
  `digitValue`.
* `PortedLayouts.keyRead_cycle_value`, `keyRead_head_value`, `keyRead_carry_value`,
  `keyRead_direct_value`, `keyRead_mirror_value`, `keyRead_directHead_value`,
  `keyRead_padding_value`: each key's read is its column, on any indicator columns.
* `ofLayouts_fieldValues`: the sent fields are the groups' linear parts.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript

/-- **A digit of a pointer is below its radix.** -/
theorem digitOf_lt (widths : List ℕ) (value u : ℕ) :
    digitOf widths value u < 2 ^ digitWidth widths u :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

namespace PortedRecords

variable {O : OracleBundle} {recordBits ports : ℕ} (records : PortedRecords O recordBits ports)
  (layouts : PortedLayouts ports)

/-- **The value of a pointer on record `g`**: the cycle pointer, or the base of port `π`. A
port past the last has the value zero. -/
def pointerValue (data : O.Data) : PointerOf → Vertex recordBits → ℕ
  | .cycle, g => records.cycle data g
  | .base π, g => if h : π < ports then records.base data ⟨π, h⟩ g else 0

/-- The honest indicator of value `v` is one exactly at the record's digit. -/
theorem indicator_eq (data : O.Data) (p : PointerOf) (u : ℕ) (g : Vertex recordBits) (v : ℕ) :
    records.indicator layouts data p u g v =
      if v = digitOf (layouts.pointerWidths p) (records.pointerValue data p g) u then 1 else 0 := by
  unfold indicator
  cases p <;> exact if_congr eq_comm rfl rfl

/-- **On honest indicators, a digit read is its weight on the record's digit.** This is
`DigitRead.value_of_digit` for the indicators that `ofLayouts` builds from the records. -/
theorem digitReadOf_value_indicator (data : O.Data) (p : PointerOf) (u : ℕ)
    (weight : ℕ → F128) (g : Vertex recordBits) :
    (layouts.digitReadOf p u weight).value (records.indicator layouts data p u g) =
      weight (digitOf (layouts.pointerWidths p) (records.pointerValue data p g) u) :=
  DigitRead.value_of_digit _ _ (digitOf_lt _ _ _) _ (records.indicator_eq layouts data p u g)

end PortedRecords

namespace PortedLayouts

variable {O : OracleBundle} {laneBits recordBits flavours ports : ℕ}
  (layouts : PortedLayouts ports) (points : PortedPoints) (origin : ℕ)
  (words : Fin flavours → Fin ports → ℕ) (routes : Fin flavours → Fin ports → Bool)
  (selector : Fin flavours → Vertex recordBits → F128)
  (increment : Fin ports → Vertex laneBits → Vertex recordBits → F128)
  (indicator : PointerOf → ℕ → Vertex recordBits → ℕ → F128)
  (draws : Fin layouts.mirrorDraws → F128)

@[simp] theorem pointerWidths_base (π : Fin ports) :
    layouts.pointerWidths (.base π) = layouts.baseWidths π := by
  simp [pointerWidths]

/-- **A digit key's linear part plus its constant is its digit read's value.**

Read `found` as: the key reads digit `u` of pointer `p` through `read` at this lane. -/
theorem keyLinear_add_keyConstant (key : EndpointKey) (lane : Vertex laneBits)
    (g : Vertex recordBits) (p : PointerOf) (u : ℕ) (read : DigitRead)
    (found : layouts.keyDigitRead points origin (vertexIndex lane) key = some (p, u, read)) :
    layouts.keyLinear points origin words routes selector increment indicator draws key lane g +
        layouts.keyConstant points origin key lane =
      read.value (indicator p u g) := by
  have linear :
      layouts.keyLinear points origin words routes selector increment indicator draws key lane g =
      match layouts.keyDigitRead points origin (vertexIndex lane) key with
      | some (p, u, read) => read.linearPart (indicator p u g)
      | none => 0 := by
    cases key <;> first | rfl | simp [keyDigitRead] at found
  rw [linear, keyConstant, found]
  rfl

/-- A digit key's value is its digit read's value on the key's indicator columns. -/
theorem digitValue_of_found (lane : ℕ) (key : EndpointKey) (g : Vertex recordBits) (p : PointerOf)
    (u : ℕ) (read : DigitRead) (found : layouts.keyDigitRead points origin lane key = some (p, u, read)) :
    layouts.digitValue points origin lane indicator key g = read.value (indicator p u g) := by
  simp only [digitValue, found]

/-- **A digit key's linear part plus its constant is its `digitValue`**, on any indicator
columns. -/
theorem keyRead_eq_digitValue (key : EndpointKey) (lane : Vertex laneBits) (g : Vertex recordBits)
    (p : PointerOf) (u : ℕ) (read : DigitRead)
    (found : layouts.keyDigitRead points origin (vertexIndex lane) key = some (p, u, read)) :
    layouts.keyLinear points origin words routes selector increment indicator draws key lane g +
        layouts.keyConstant points origin key lane =
      layouts.digitValue points origin (vertexIndex lane) indicator key g := by
  rw [layouts.keyLinear_add_keyConstant points origin words routes selector increment indicator
    draws key lane g p u read found, layouts.digitValue_of_found points origin indicator _ key g p u
    read found]

/-- A key other than a head entry reads the same on every lane. -/
theorem digitValue_lane (lane : ℕ) (key : EndpointKey) (g : Vertex recordBits)
    (free : ∀ π u carryIn carryOut, key ≠ .head π u carryIn carryOut) :
    layouts.digitValue points origin lane indicator key g =
      layouts.digitValue points origin 0 indicator key g := by
  cases key <;> first | rfl | exact absurd rfl (free _ _ _ _)

/-- **Two reads of a digit with the same weights on its values have the same value**, on any
indicator columns. -/
theorem digitReadOf_value_congr (p : PointerOf) (u : ℕ) (weight weight' : ℕ → F128)
    (same : ∀ v < 2 ^ digitWidth (layouts.pointerWidths p) u, weight v = weight' v)
    (columns : ℕ → F128) :
    (layouts.digitReadOf p u weight).value columns =
      (layouts.digitReadOf p u weight').value columns := by
  simp only [DigitRead.value, DigitRead.linearPart, DigitRead.constant, DigitRead.coefficient,
    digitReadOf, ↓reduceIte, same 0 (Nat.two_pow_pos _)]
  refine congrArg (· + weight' 0) (Finset.sum_congr rfl fun v hv => ?_)
  rw [same v (Finset.mem_range.mp hv)]

/-- A cycle key reads its cycle column, on any indicator columns. -/
theorem keyRead_cycle_value (place : CyclePlace) (u : ℕ) (lane : Vertex laneBits)
    (g : Vertex recordBits) :
    layouts.keyLinear points origin words routes selector increment indicator draws
        (.cycle place u) lane g + layouts.keyConstant points origin (.cycle place u) lane =
      layouts.digitValue points origin 0 indicator (.cycle place u) g :=
  (layouts.keyRead_eq_digitValue points origin words routes selector increment indicator draws
    (.cycle place u) lane g .cycle u _ rfl).trans
    (layouts.digitValue_lane points origin indicator _ _ g fun _ _ _ _ h => by cases h)

/-- A head key reads its head column, on any indicator columns. -/
theorem keyRead_head_value (π : Fin ports) (u : ℕ) (carryIn carryOut : Bool)
    (lane : Vertex laneBits) (g : Vertex recordBits) :
    layouts.keyLinear points origin words routes selector increment indicator draws
        (.head π u carryIn carryOut) lane g +
        layouts.keyConstant points origin (.head π u carryIn carryOut) lane =
      layouts.digitValue points origin (vertexIndex lane) indicator (.head π u carryIn carryOut) g :=
  layouts.keyRead_eq_digitValue points origin words routes selector increment indicator draws
    (.head π u carryIn carryOut) lane g (.base π) u _ (by simp [keyDigitRead]; rfl)

/-- A carry key reads its carry column, on any indicator columns. -/
theorem keyRead_carry_value (π : Fin ports) (u : ℕ) (generate : Bool) (addend : ℕ)
    (lane : Vertex laneBits) (g : Vertex recordBits) :
    layouts.keyLinear points origin words routes selector increment indicator draws
        (.carry π u generate addend) lane g +
        layouts.keyConstant points origin (.carry π u generate addend) lane =
      layouts.digitValue points origin 0 indicator (.carry π u generate addend) g :=
  (layouts.keyRead_eq_digitValue points origin words routes selector increment indicator draws
    (.carry π u generate addend) lane g (.base π) u _ (by simp [keyDigitRead]; rfl)).trans
    (layouts.digitValue_lane points origin indicator _ _ g fun _ _ _ _ h => by cases h)

/-- A direct key reads its direct column, on any indicator columns. -/
theorem keyRead_direct_value (π : Fin ports) (u : ℕ) (lane : Vertex laneBits)
    (g : Vertex recordBits) :
    layouts.keyLinear points origin words routes selector increment indicator draws
        (.direct π u) lane g + layouts.keyConstant points origin (.direct π u) lane =
      layouts.digitValue points origin 0 indicator (.direct π u) g :=
  (layouts.keyRead_eq_digitValue points origin words routes selector increment indicator draws
    (.direct π u) lane g (.base π) u _ (by simp [keyDigitRead]; rfl)).trans
    (layouts.digitValue_lane points origin indicator _ _ g fun _ _ _ _ h => by cases h)

/-- A mirror key reads its mirror column, on any indicator columns. -/
theorem keyRead_mirror_value (π : Fin ports) (u : ℕ) (lane : Vertex laneBits)
    (g : Vertex recordBits) :
    layouts.keyLinear points origin words routes selector increment indicator draws
        (.mirror π u) lane g + layouts.keyConstant points origin (.mirror π u) lane =
      layouts.digitValue points origin 0 indicator (.mirror π u) g :=
  (layouts.keyRead_eq_digitValue points origin words routes selector increment indicator draws
    (.mirror π u) lane g (.base π) u _ (by simp [keyDigitRead]; rfl)).trans
    (layouts.digitValue_lane points origin indicator _ _ g fun _ _ _ _ h => by cases h)

/-- **The padding key reads the weighed padding column**, on any indicator columns: each
digit's padding read, its linear part plus a zero constant, weighed by its padding draw. -/
theorem keyRead_padding_value (π : Fin ports) (lane : Vertex laneBits) (g : Vertex recordBits) :
    layouts.keyLinear points origin words routes selector increment indicator draws
        (.padding π) lane g + layouts.keyConstant points origin (.padding π) lane =
      ∑ u, draws (layouts.paddingSlotOf π u) *
        (layouts.digitReadOf (.base π) u paddingWeight).value (indicator (.base π) u g) := by
  have constant : layouts.keyConstant points origin (.padding π) lane = 0 := by
    simp [keyConstant, keyDigitRead]
  rw [constant, add_zero]
  simp only [keyLinear, π.isLt, ↓reduceDIte]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp [DigitRead.value, DigitRead.constant, digitReadOf, paddingWeight]

end PortedLayouts

/-! ### Direct reads through a head entry -/

/-- **A head weight on a lane-free digit is the direct weight.** When the digit starts at or
above the lane bits, the lane adds nothing to it. With no carry in or out, the head entry on a
digit value below the radix is that value's equality weight.

`crates/binary-jolt-verifier/src/stages/link/pointer/shifted.rs::PointerFactorPlan::new` -/
theorem headWeight_of_laneFree (widths : List ℕ) (lanes : ℕ) (address : ℕ → F128) (lane u v : ℕ)
    (free : lanes ≤ digitStart widths u) (hv : v < 2 ^ digitWidth widths u) :
    headWeight widths lanes address lane u false false v =
      digitWeight address (digitStart widths u) (digitWidth widths u) v := by
  have below : lane % 2 ^ lanes < 2 ^ digitStart widths u :=
    lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right two_pos free)
  have zero : laneDigit widths lanes lane u = 0 := by
    simp [laneDigit, Nat.div_eq_of_lt below]
  simp [headWeight, zero, Nat.div_eq_of_lt hv, Nat.mod_eq_of_lt hv]

/-- **A lane-free head entry with no carries reads the direct column**, on any indicator columns.
Its weights agree with the direct read's on every digit value. -/
theorem PortedLayouts.keyRead_directHead_value {laneBits recordBits flavours ports : ℕ}
    (layouts : PortedLayouts ports) (points : PortedPoints) (origin : ℕ)
    (words : Fin flavours → Fin ports → ℕ) (routes : Fin flavours → Fin ports → Bool)
    (selector : Fin flavours → Vertex recordBits → F128)
    (increment : Fin ports → Vertex laneBits → Vertex recordBits → F128)
    (indicator : PointerOf → ℕ → Vertex recordBits → ℕ → F128)
    (draws : Fin layouts.mirrorDraws → F128) (π : Fin ports) (u : ℕ)
    (free : layouts.portLaneBits π ≤ digitStart (layouts.baseWidths π) u)
    (lane : Vertex laneBits) (g : Vertex recordBits) :
    layouts.keyLinear points origin words routes selector increment indicator draws
        (.head π u false false) lane g +
        layouts.keyConstant points origin (.head π u false false) lane =
      layouts.digitValue points origin 0 indicator (.direct π u) g := by
  rw [layouts.keyLinear_add_keyConstant points origin words routes selector increment indicator
    draws _ lane g (.base π) u _ (by simp [PortedLayouts.keyDigitRead]; rfl),
    layouts.digitValue_of_found points origin indicator 0 _ g (.base π) u _
      (by simp [PortedLayouts.keyDigitRead]; rfl)]
  refine layouts.digitReadOf_value_congr _ _ _ _ (fun v hv => ?_) _
  exact headWeight_of_laneFree _ _ _ _ _ _ free (by simpa using hv)

namespace PortedPlan

variable {recordBits flavours ports : ℕ} (plan : PortedPlan recordBits flavours ports)
  (layouts : PortedLayouts ports) (words : Fin flavours → Fin ports → ℕ)
  (routes : Fin flavours → Fin ports → Bool)

/-- **The candidate reads of a family's plan**, in Rust's order: what `groups` groups. -/
def candidateReads : List (EndpointKey × Option (PointerOf × ℕ)) :=
  plan.shape.candidates plan.cyclePlaces (wordForms words routes).length
    (sentFlags plan.source words)
    layouts.cycleWidths.length

/-- **A head entry that is a direct read carries nothing.** Rust takes the direct read of a digit
from its head entry with no carry in or out, and only when the digit starts above the lane bits.

Why it is a law. The plan's `directHead` is an input here. Rust sets it to the first entry of
the digit's carry matrix when the digit does not vary with the lane.

`crates/binary-jolt-verifier/src/stages/link/pointer/shifted.rs::PointerFactorPlan::new` -/
def DirectHeadsLaneFree : Prop :=
  ∀ (π : Fin ports) (u : ℕ) carryIn carryOut,
    plan.directHead π u = some (carryIn, carryOut) →
      carryIn = false ∧ carryOut = false ∧
        layouts.portLaneBits π ≤ digitStart (layouts.baseWidths π) u

/-- **The plan lists every digit read that the formulas use**, each with the digit it reads.

How to read it. The members read the cycle digits at the read endpoint, and at the value
endpoint when some used port has an output view, so the family writes. They read every head
factor,
every carry factor of a used port, the direct and mirrored reads of each mirrored digit, and the
padding read of each port whose padding blocks are non-empty. These are the reads Rust lists. A digit whose direct read is a head entry lists that
entry instead. Each must appear in `candidateReads`, so that it reaches a group or is a skipped
constant read.

Why it is a law. `plan.shape` is an input here. Rust builds the candidates from the same read
plan that gives the members their reads, so every read the members use is a candidate.

`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::PortFamily::grouped`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/reads.rs::ReadPlan::new` -/
structure ListsReads : Prop where
  /-- Every cycle digit at the read endpoint, and at the value endpoint when the family writes. -/
  cycle : ∀ (e : CycleEndpoint) (u : Fin layouts.cycleWidths.length),
    (e = .value → ∃ f π, 0 < words f π ∧ routes f π = true) →
    (EndpointKey.cycle e.place u, some (PointerOf.cycle, (u : ℕ))) ∈
      plan.candidateReads layouts words routes
  /-- Every head factor. -/
  head : ∀ (π : Fin ports) (t : Fin (layouts.paths π).length)
    (k : Fin (layouts.baseWidths π).length),
    (EndpointKey.head π k (pathCarryIn ((layouts.paths π).get t) k)
      (((layouts.paths π).get t).getD k false), some (PointerOf.base π, (k : ℕ))) ∈
      plan.candidateReads layouts words routes
  /-- Every carry factor of a used port. -/
  carry : ∀ (f : Fin flavours) (π : Fin ports) (j : Fin (layouts.generators π (words f π)).length)
    (k : ℕ), (layouts.generators π (words f π)).get j + k < (layouts.baseWidths π).length →
    (EndpointKey.carry π ((layouts.generators π (words f π)).get j + k) (k == 0)
      (boundAddend (layouts.baseWidths π) (words f π)
        ((layouts.generators π (words f π)).get j + k)),
      some (PointerOf.base π, (layouts.generators π (words f π)).get j + k)) ∈
      plan.candidateReads layouts words routes
  /-- The direct read of a mirrored digit, or its head entry when one is the direct read. -/
  direct : ∀ (π : Fin ports) (u : Fin (layouts.baseWidths π).length),
    (layouts.baseWidths π).get u ≠ 1 →
      ((plan.directHead π u).elim (EndpointKey.direct π u) fun h => EndpointKey.head π u h.1 h.2,
        some (PointerOf.base π, (u : ℕ))) ∈ plan.candidateReads layouts words routes
  /-- The mirrored read of a mirrored digit. -/
  mirror : ∀ (π : Fin ports) (u : Fin (layouts.baseWidths π).length),
    (layouts.baseWidths π).get u ≠ 1 →
      (EndpointKey.mirror π u, some (PointerOf.base π, (u : ℕ))) ∈ plan.candidateReads layouts words routes
  /-- The padding read of a port with padding blocks. -/
  padding : ∀ π : Fin ports, plan.shape.padded π = true →
    (EndpointKey.padding π, (none : Option (PointerOf × ℕ))) ∈ plan.candidateReads layouts words routes

end PortedPlan

/-! ### The sent fields -/

/-- **The sent fields are the groups' linear parts**, in the plan's order. Field `i` is the
linear part of group `i`'s first key, on the committed indicators, at the member's point. -/
theorem ofLayouts_fieldValues {O : OracleBundle} {S : Type} {laneBits recordBits flavours ports : ℕ}
    (layouts : PortedLayouts ports) (points : PortedPoints)
    (indicator : O.Data → PointerOf → ℕ → Vertex recordBits → ℕ → F128)
    (words : Fin flavours → Fin ports → ℕ) (routes : Fin flavours → Fin ports → Bool)
    (selector : O.Data → Fin flavours → Vertex recordBits → F128)
    (increment : O.Data → Fin ports → Vertex laneBits → Vertex recordBits → F128)
    (plan : PortedPlan recordBits flavours ports) (pointBits : ℕ) (claims : PortedClaims S)
    (degrees : PortedDegrees laneBits recordBits) (data : O.Data)
    (draws : Fin layouts.mirrorDraws → F128) (point : Fin (laneBits + recordBits) → F128) :
    List.ofFn ((PortedGeometry.ofLayouts layouts points indicator words routes selector increment
        plan pointBits claims degrees).fieldValues data draws point) =
      (plan.groups layouts words routes).map fun group => MvPolynomial.eval point
        (gridColumn (layouts.keyLinear points plan.origin words routes (selector data) (increment data)
          (indicator data) draws group.first)) := by
  apply List.ext_getElem
  · simp [PortedGeometry.ofLayouts]
  · intro i _ _
    simp [PortedGeometry.ofLayouts]

end BinaryJoltQed.Piop.Reduce.Ports.Ported
