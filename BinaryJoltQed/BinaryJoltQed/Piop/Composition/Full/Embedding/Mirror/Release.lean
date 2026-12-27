import BinaryJoltQed.Piop.Composition.Full.Embedding.Mirror.Retained
import BinaryJoltQed.Spec.Full.Epoch1.Release

/-!
# The size law of the registered rows

`ReleaseSizes` bounds the trace mask of a registration by the exponents 1 to 28 and its RAM mask
by the exponents up to 31. Header admission does not imply it: it checks the exponents against
the registration's own masks. Release admission does: the soundness certificate admits a row only
inside one of its domains, and every domain's trace and RAM masks lie within those bounds. The
Node row, the one row of the descriptor table that Lean builds as a full registration, follows
the law too.

## Main results

* `releaseSizes_of_releaseAdmitted`: release admission gives the size law.
* `releaseSizes_nodeFields`: the Node row follows the size law.
* `placementAdmitted_of_releaseAdmitted`: at the placement mirror, release admission of an
  in-scope shape gives today's placement check at the projection.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Bytecode

/-- Mask inclusion is transitive. -/
theorem maskSubset_trans {mask middle allowed : ℕ} (inner : maskSubset mask middle = true)
    (outer : maskSubset middle allowed = true) : mask &&& allowed = mask := by
  simp only [maskSubset, beq_iff_eq] at inner outer
  rw [← inner, Nat.land_assoc, outer]

/-- **Every domain of the certificate has traces from 1 to at most 28 and RAM up to 31.** The
standard domains have traces 1 to 28 and RAM 5 to 31, the Node domain traces 1 to 26 and RAM 5
to 24.

`crates/binary-jolt-verifier/src/admission/descriptor/soundness_generated.rs::domains` -/
theorem certifiedSizes :
    certificateArms.all (fun arm => arm.2.2.all fun domain =>
      maskSubset domain.sizes.traceBits (_root_.BinaryJoltQed.Full.exponentMask 1 28) &&
        maskSubset domain.sizes.ramBits (_root_.BinaryJoltQed.Full.exponentMask 0 31)) = true := by
  decide +kernel

/-- A domain of a certificate key is a domain of some arm of the certificate. -/
theorem mem_certifiedDomains {mask : ℕ} {key : CertificateKey} {domain : CertifiedDomain}
    (listed : domain ∈ certifiedDomains mask key) :
    ∃ arm ∈ certificateArms, domain ∈ arm.2.2 := by
  unfold certifiedDomains at listed
  cases found : certificateArms.find? (fun arm => decide (mask ∈ arm.1 ∧ key ∈ arm.2.1)) with
  | none =>
    rw [found] at listed
    simp at listed
  | some arm =>
    simp only [found, Option.map_some, Option.getD_some] at listed
    exact ⟨arm, List.mem_of_find?_eq_some found, listed⟩

/-- **Release admission gives the size law.** The release policy admits a row only when some
domain of the certificate contains it, so its trace and RAM masks are subsets of the domain's,
which lie within 1 to 28 and up to 31 (`certifiedSizes`).

Read `releaseSizes_of_releaseAdmitted admitted`.

`crates/binary-jolt-verifier/src/admission/descriptor/policy.rs::DescriptorPolicy::admit_row`,
`crates/binary-jolt-verifier/src/admission/descriptor/soundness.rs::Domain::contains` -/
theorem releaseSizes_of_releaseAdmitted {r : Full.Epoch1.Registration}
    (admitted : releaseAdmitted r = true) : ReleaseSizes r := by
  simp only [releaseAdmitted, Bool.and_eq_true] at admitted
  obtain ⟨-, routed⟩ := admitted
  cases route : r.route with
  | none => simp [route] at routed
  | some way =>
    simp only [route, covered, Bool.and_eq_true] at routed
    obtain ⟨domain, listed, contains⟩ := List.any_eq_true.mp routed.2
    obtain ⟨arm, armMem, domainMem⟩ := mem_certifiedDomains listed
    have bounds := List.all_eq_true.mp (List.all_eq_true.mp certifiedSizes arm armMem) domain
      domainMem
    simp only [Bool.and_eq_true] at bounds
    simp only [CertifiedDomain.contains, Bool.and_eq_true, and_assoc] at contains
    exact ⟨maskSubset_trans contains.1 bounds.1, maskSubset_trans contains.2.1 bounds.2⟩

/-- **The Node row follows the size law.** Its traces run from 1 to 26 and its RAM from 5 to 24.

`crates/binary-jolt-verifier/src/admission/descriptor/rows.rs::node_fields` -/
theorem releaseSizes_nodeFields : ReleaseSizes Full.Epoch1.nodeFields := by
  unfold ReleaseSizes
  decide

/-- **At the placement mirror, release admission of an in-scope shape gives today's placement
check at the projection.** Release admission gives header admission and the size law, and the
placement law holds at the mirror (`placementLaw_placementMirrors`).

Read `placementAdmitted_of_releaseAdmitted scope admitted finalPc`.

`crates/binary-jolt-verifier/src/admission/descriptor/policy.rs::DescriptorPolicy::admit_row`,
`crates/binary-jolt-verifier/src/statement.rs::FamilyDescriptor::with_retained_layout` -/
theorem placementAdmitted_of_releaseAdmitted {outside : OutsidePlacement} {parts : TabledParts}
    {core : Spec.Epoch1.Shape} {placement : _root_.BinaryJoltQed.Full.Placement}
    {plan : Option _root_.BinaryJoltQed.Full.JointPlan}
    (scope : core.configuration.InScope = true)
    (admitted : (shapeOf core placement plan).ReleaseAdmitted (placementMirrors outside parts))
    (finalPc : UInt64) :
    Spec.Epoch1.PlacementAdmitted core.registration
      ((shapeOf core placement plan).core.header finalPc) core.logKBytecode
      (basePlacement placement) :=
  placementLaw_placementMirrors core placement plan scope
    (releaseSizes_of_releaseAdmitted admitted.release) admitted.header finalPc

end BinaryJoltQed.Spec.Full.Epoch1
