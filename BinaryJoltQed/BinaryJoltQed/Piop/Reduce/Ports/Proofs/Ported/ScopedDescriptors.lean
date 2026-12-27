import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.ScopedLaws
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Increment
import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.LayoutGeometry
import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.Bigint

/-!
# The scoped degrees of a family built from its pointer layouts

A ported family's round degrees are an input of its geometry (`PortedDegrees`). Rust does not
read them from a table: it computes each member's degrees from the scopes of the member's columns
(`PortedScopes.DegreesAgree`). This file gives a family built from its pointer layouts those
scopes, so its degrees can be set to the scoped ones, and proves the degree laws for them.

Every column's scope but a head read's is fixed by its kind. A head factor of digit $u$ of port
$\pi$ reads the lane index only through $\ell_u$, the bits of $\ell$ in the digit's bit range
below the port's lane bits $\log_2 N_\pi$ (`laneDigit`). So it ignores every lane bit outside
that range, which is Rust's chunk range clipped to the port's lane bits. This holds on any
committed indicator columns, one-hot or not, so the scopes need no premise.

The scoped degrees read only the geometry's shape: the ports, the word counts, the routes, the
head and carry products and the padding blocks, never the degrees given to the geometry. So
setting the geometry's degrees to the scoped ones computed with any degrees is a fixed point:
the scopes of the new descriptor give the same degrees (`PortedScopes.ofLayouts_degreesAgree`).
A Keccak partition and an Xbigint class are both of this form.

## Main definitions

* `PortedLayouts.chunkLanes`: the lane bits that a head factor reads.
* `PortedScopes.degrees`: the four members' scoped degrees as a geometry input.
* `PortedScopes.ofLayouts`: the scopes of a family built from its layouts.
* `layoutScopedDegrees`, `keccakScopedDegrees`, `bigintScopedDegrees`: the scoped degrees.

## Main statements

* `PortedScopes.ofLayouts_degreesAgree`: those degrees are the scoped ones.
* `ofLayouts_scopedDegreeLaws`, `keccakDescriptor_scopedDegreeLaws`,
  `bigintDescriptor_scopedDegreeLaws`: the degree laws, with no premise.

`crates/binary-jolt-verifier/src/stages/reduce/ports/builder.rs::Builder::finish`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/builder.rs::Builder::head_scope`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/reads.rs::ReadPlan::new`
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript
open BinaryJoltQed.Piop.Ports (KeccakPortRecord BigintPortRecord)
open Memory.Read.Epoch1 (Endpoint FamilyReads)

variable {O : OracleBundle} {S : Type}

/-! ## Lane bits of a head factor -/

/-- **Bit `j` of a Boolean point's index** is its coordinate `j`, and zero past the last. -/
theorem testBit_vertexIndex {n : ℕ} (vertex : Vertex n) (j : ℕ) :
    (vertexIndex vertex).testBit j = if h : j < n then decide (vertex ⟨j, h⟩ = 1) else false := by
  rw [vertexIndex_eq]
  split_ifs with h
  · have bit := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv vertex) ⟨j, h⟩
    rw [Equiv.symm_apply_apply] at bit
    rw [Nat.testBit_eq_decide_div_mod_eq]
    exact decide_eq_decide.mpr (by
      rw [← bit]
      exact ⟨fun e => Fin.ext e, fun e => congrArg Fin.val e⟩)
  · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (finFunctionFinEquiv vertex).isLt
      (Nat.pow_le_pow_right (by norm_num) (Nat.not_lt.1 h)))

/-- **Flipping coordinate `i` of a Boolean point keeps every other bit of its index.** -/
theorem testBit_vertexIndex_update {n : ℕ} (vertex : Vertex n) (i : Fin n) (bit : Fin 2)
    {j : ℕ} (ne : j ≠ i) :
    (vertexIndex (Function.update vertex i bit)).testBit j = (vertexIndex vertex).testBit j := by
  rw [testBit_vertexIndex, testBit_vertexIndex]
  split_ifs with h
  · rw [Function.update_of_ne fun e => ne (congrArg Fin.val e)]
  · rfl

/-- **Bit `k` of a head digit's lane part** is lane bit $s_u + k$, when $k$ is below the digit's
width and $s_u + k$ below the port's lane bits. -/
theorem testBit_laneDigit (widths : List ℕ) (lanes lane u k : ℕ) :
    (laneDigit widths lanes lane u).testBit k = (decide (k < digitWidth widths u) &&
      (decide (k + digitStart widths u < lanes) && lane.testBit (k + digitStart widths u))) := by
  simp only [laneDigit, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]

/-- **A head digit's lane part ignores a lane bit outside its range**: two lane indices that
agree off bit `i` have the same part, when `i` lies outside the digit's bit range clipped to the
port's lane bits. -/
theorem laneDigit_eq_of_outside (widths : List ℕ) (lanes u i : ℕ) {a b : ℕ}
    (out : ¬ (min (digitStart widths u) lanes ≤ i ∧
      i < min (digitStart widths u + digitWidth widths u) lanes))
    (same : ∀ j, j ≠ i → a.testBit j = b.testBit j) :
    laneDigit widths lanes a u = laneDigit widths lanes b u := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_laneDigit, testBit_laneDigit]
  by_cases width : k < digitWidth widths u
  · by_cases low : k + digitStart widths u < lanes
    · rw [same _ fun e => out ⟨by omega, by omega⟩]
    · simp only [low, decide_false, Bool.false_and, Bool.and_false]
  · simp only [width, decide_false, Bool.false_and]

namespace PortedLayouts

variable {ports : ℕ} (layouts : PortedLayouts ports)

/-- **The lane bits that a head factor of digit `u` of port `π` reads**: the digit's bit range,
both ends clipped to the port's lane bits $\log_2 N_\pi$. An empty range means the factor reads
no lane bit.

`crates/binary-jolt-verifier/src/stages/reduce/ports/reads.rs::ReadPlan::new`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/family.rs::chunk_lanes` -/
def chunkLanes (π : Fin ports) (u : ℕ) : ℕ × ℕ :=
  (min (digitStart (layouts.baseWidths π) u) (layouts.portLaneBits π),
    min (digitStart (layouts.baseWidths π) u + digitWidth (layouts.baseWidths π) u)
      (layouts.portLaneBits π))

/-- **A head read ignores the lane bits outside its chunk**, on any committed indicator columns:
the lane enters the read only through the digit's lane part. -/
theorem digitValue_head_update {recordBits laneBits : ℕ} (points : PortedPoints) (origin : ℕ)
    (indicator : PointerOf → ℕ → Vertex recordBits → ℕ → F128) (π : Fin ports) (u : ℕ)
    (carryIn carryOut : Bool) (lane : Vertex laneBits) (i : Fin laneBits) (bit : Fin 2)
    (out : ¬ ((layouts.chunkLanes π u).1 ≤ i ∧ (i : ℕ) < (layouts.chunkLanes π u).2))
    (g : Vertex recordBits) :
    layouts.digitValue points origin (vertexIndex (Function.update lane i bit)) indicator
        (.head π u carryIn carryOut) g =
      layouts.digitValue points origin (vertexIndex lane) indicator
        (.head π u carryIn carryOut) g := by
  have part := laneDigit_eq_of_outside (layouts.baseWidths π) (layouts.portLaneBits π) u i out
    fun _ ne => testBit_vertexIndex_update lane i bit ne
  have weight : headWeight (layouts.baseWidths π) (layouts.portLaneBits π) points.address
      (vertexIndex (Function.update lane i bit)) u carryIn carryOut =
        headWeight (layouts.baseWidths π) (layouts.portLaneBits π) points.address
          (vertexIndex lane) u carryIn carryOut := by
    funext v
    simp only [headWeight, part]
  simp only [digitValue, keyDigitRead, π.isLt, ↓reduceDIte, Fin.eta, weight]

end PortedLayouts

/-! ## The scoped degrees as a geometry input -/

namespace PortedScopes

variable {descriptor : PortedDescriptor O S} (scopes : PortedScopes descriptor)

/-- **The four members' scoped degrees**, in the form a geometry takes its degrees: access and
write over the lane bits then the record bits, bounds and one-hot over the record bits.

`crates/binary-jolt-verifier/src/stages/reduce/ports/builder.rs::Builder::finish` -/
def degrees : PortedDegrees descriptor.laneBits descriptor.recordBits :=
  ⟨scopes.accessDegrees, scopes.writeDegrees, descriptor.scopedBoundsDegrees,
    descriptor.scopedOneHotDegrees⟩

end PortedScopes

section Layouts

variable {laneBits recordBits flavours ports : ℕ} (words : Fin flavours → Fin ports → ℕ)
  (routes : Fin flavours → Fin ports → Bool)
  (selector : O.Data → Fin flavours → Vertex recordBits → F128)
  (increment : O.Data → Fin ports → Vertex laneBits → Vertex recordBits → F128)
  (inWeight outWeight : S → Fin ports → Vertex laneBits → Vertex recordBits → F128)
  (layouts : PortedLayouts ports) (points : PortedPoints)
  (indicator : O.Data → PointerOf → ℕ → Vertex recordBits → ℕ → F128)
  (plan : PortedPlan recordBits flavours ports) (pointBits : ℕ) (claims : PortedClaims S)

/-- The descriptor of a family built from its layouts, with round degrees `degrees`. -/
local notation "layoutDescriptor" degrees => PortedDescriptor.ofGeometry laneBits recordBits
  flavours ports words routes selector increment inWeight outWeight
  (PortedGeometry.ofLayouts layouts points indicator words routes selector increment plan
    pointBits claims degrees)

/-- **The scopes of a family built from its pointer layouts.** A head factor of digit $u$ of port
$\pi$ reads the lane bits of `chunkLanes π u` and every record bit.

`crates/binary-jolt-verifier/src/stages/reduce/ports/builder.rs::Builder::head_scope` -/
def PortedScopes.ofLayouts (degrees : PortedDegrees laneBits recordBits) :
    PortedScopes (layoutDescriptor degrees) where
  headLanes π _ factor := layouts.chunkLanes π factor
  head_ignores data π _ factor i out lane record bit :=
    layouts.digitValue_head_update points plan.origin (indicator data) π factor _ _ lane i bit
      out record

/-- **The scoped degrees of a family built from its layouts.** They read the geometry's shape
and never `degrees`, which only completes the descriptor that the scopes are stated on.

`crates/binary-jolt-verifier/src/stages/reduce/ports/builder.rs::Builder::finish` -/
def layoutScopedDegrees (degrees : PortedDegrees laneBits recordBits) :
    PortedDegrees laneBits recordBits :=
  (PortedScopes.ofLayouts words routes selector increment inWeight outWeight layouts points
    indicator plan pointBits claims degrees).degrees

/-- **The scoped degrees do not depend on the degrees that complete the descriptor.** -/
theorem layoutScopedDegrees_eq (degrees degrees' : PortedDegrees laneBits recordBits) :
    layoutScopedDegrees words routes selector increment inWeight outWeight layouts points
        indicator plan pointBits claims degrees =
      layoutScopedDegrees words routes selector increment inWeight outWeight layouts points
        indicator plan pointBits claims degrees' :=
  rfl

/-- **A family built from its layouts, with its degrees set to the scoped ones, has the scoped
degrees**: the scopes of the new descriptor give back the degrees it was given. -/
theorem PortedScopes.ofLayouts_degreesAgree (degrees : PortedDegrees laneBits recordBits) :
    (PortedScopes.ofLayouts words routes selector increment inWeight outWeight layouts points
      indicator plan pointBits claims (layoutScopedDegrees words routes selector increment
        inWeight outWeight layouts points indicator plan pointBits claims
          degrees)).DegreesAgree :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- **The degree laws of a family built from its layouts, at its scoped degrees**, with no
premise: each member's summand fits the degrees that Rust computes from the columns' scopes.

`crates/binary-jolt-verifier/src/stages/reduce/ports/builder.rs::Builder::finish` -/
theorem ofLayouts_scopedDegreeLaws (degrees : PortedDegrees laneBits recordBits) :
    (layoutDescriptor (layoutScopedDegrees words routes selector increment inWeight outWeight
      layouts points indicator plan pointBits claims degrees)).DegreeLaws :=
  PortedScopes.degreeLaws _ (PortedScopes.ofLayouts_degreesAgree words routes selector increment
    inWeight outWeight layouts points indicator plan pointBits claims degrees)

end Layouts

/-! ## A Keccak partition and an Xbigint class -/

section Families

variable (capacity : ℕ) (p : Fin 6 → F128) (endpoints : S → List Endpoint) (points : PortedPoints)
  (pointBits : ℕ) (claims : PortedClaims S)

/-- **The scoped degrees of a Keccak partition** built from its layouts. `degrees` only completes
the descriptor that the scopes are stated on (`layoutScopedDegrees_eq`).

`crates/binary-jolt-verifier/src/stages/link/keccak_port/geometry.rs::port_family` -/
def keccakScopedDegrees (sponge : Bool) (called : Fin 2 → Bool)
    (records : O.Data → List KeccakPortRecord) (layouts : PortedLayouts (keccakPortCount sponge))
    (indicator : O.Data → PointerOf → ℕ → Vertex (keccakRecordBits capacity) → ℕ → F128)
    (plan : PortedPlan (keccakRecordBits capacity) 2 (keccakPortCount sponge))
    (degrees : PortedDegrees (keccakLaneBits sponge called) (keccakRecordBits capacity)) :
    PortedDegrees (keccakLaneBits sponge called) (keccakRecordBits capacity) :=
  layoutScopedDegrees (keccakWords sponge called) (keccakRoutes sponge called)
    (fun data => keccakSelector (records data))
    (fun data => keccakIncrement sponge p (records data))
    (fun statement => pushedWeight (FamilyReads.memoryWeight ⟨[], endpoints statement⟩))
    (fun statement => pushedWeight (FamilyReads.incrementWeight ⟨[], endpoints statement⟩))
    layouts points indicator plan pointBits claims degrees

/-- **The degree laws of a Keccak partition at its scoped degrees**, with no premise.

`crates/binary-jolt-verifier/src/stages/reduce/ports/builder.rs::Builder::finish` -/
theorem keccakDescriptor_scopedDegreeLaws (sponge : Bool) (called : Fin 2 → Bool)
    (records : O.Data → List KeccakPortRecord) (layouts : PortedLayouts (keccakPortCount sponge))
    (indicator : O.Data → PointerOf → ℕ → Vertex (keccakRecordBits capacity) → ℕ → F128)
    (plan : PortedPlan (keccakRecordBits capacity) 2 (keccakPortCount sponge))
    (degrees : PortedDegrees (keccakLaneBits sponge called) (keccakRecordBits capacity)) :
    (keccakDescriptor sponge called capacity records p endpoints
      (PortedGeometry.ofLayouts layouts points indicator (keccakWords sponge called)
        (keccakRoutes sponge called) (fun data => keccakSelector (records data))
        (fun data => keccakIncrement sponge p (records data)) plan pointBits claims
        (keccakScopedDegrees capacity p endpoints points pointBits claims sponge called records
          layouts indicator plan degrees))).DegreeLaws :=
  ofLayouts_scopedDegreeLaws _ _ _ _ _ _ layouts points indicator plan pointBits claims degrees

/-- **The scoped degrees of an Xbigint class** built from its layouts. `degrees` only completes
the descriptor that the scopes are stated on (`layoutScopedDegrees_eq`).

`crates/binary-jolt-verifier/src/statement/bigint/ports.rs::port_family` -/
def bigintScopedDegrees (flavour : Fin 10) (live : ℕ)
    (records : O.Data → List (BigintPortRecord flavour))
    (layouts : PortedLayouts (bigintPortCount flavour))
    (indicator : O.Data → PointerOf → ℕ → Vertex (bigintRecordBits capacity) → ℕ → F128)
    (plan : PortedPlan (bigintRecordBits capacity) 1 (bigintPortCount flavour))
    (degrees : PortedDegrees (bigintLaneBits flavour) (bigintRecordBits capacity)) :
    PortedDegrees (bigintLaneBits flavour) (bigintRecordBits capacity) :=
  layoutScopedDegrees (bigintWords flavour) (bigintRoutes flavour) (fun _ => bigintSelector live)
    (fun data => bigintIncrement flavour p (records data))
    (fun statement => pushedWeight (FamilyReads.memoryWeight ⟨[], endpoints statement⟩))
    (fun statement => pushedWeight (FamilyReads.incrementWeight ⟨[], endpoints statement⟩))
    layouts points indicator plan pointBits claims degrees

/-- **The degree laws of an Xbigint class at its scoped degrees**, with no premise.

`crates/binary-jolt-verifier/src/stages/reduce/ports/builder.rs::Builder::finish` -/
theorem bigintDescriptor_scopedDegreeLaws (flavour : Fin 10) (live : ℕ)
    (records : O.Data → List (BigintPortRecord flavour))
    (layouts : PortedLayouts (bigintPortCount flavour))
    (indicator : O.Data → PointerOf → ℕ → Vertex (bigintRecordBits capacity) → ℕ → F128)
    (plan : PortedPlan (bigintRecordBits capacity) 1 (bigintPortCount flavour))
    (degrees : PortedDegrees (bigintLaneBits flavour) (bigintRecordBits capacity)) :
    (bigintDescriptor flavour capacity live records p endpoints
      (PortedGeometry.ofLayouts layouts points indicator (bigintWords flavour)
        (bigintRoutes flavour) (fun _ => bigintSelector live)
        (fun data => bigintIncrement flavour p (records data)) plan pointBits claims
        (bigintScopedDegrees capacity p endpoints points pointBits claims flavour live records
          layouts indicator plan degrees))).DegreeLaws :=
  ofLayouts_scopedDegreeLaws _ _ _ _ _ _ layouts points indicator plan pointBits claims degrees

end Families

end BinaryJoltQed.Piop.Reduce.Ports.Ported
