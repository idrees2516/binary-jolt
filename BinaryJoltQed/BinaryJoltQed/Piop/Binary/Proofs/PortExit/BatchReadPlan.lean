import BinaryJoltQed.Piop.Binary.Proofs.PortExit.ClassLink
import BinaryJoltQed.Piop.Binary.Proofs.PortedExit

/-!
# A family's read plan and endpoints, built as Rust builds them

Lean's port exit takes each family's read plan and endpoints as inputs. Its premises say how
they relate to the port and the batch. This file builds them as Rust does. At the plan built
here, the premises `keccakUnstraddled`, `bigintUnstraddled` and `bigintLinked` of
`PortInventory.portChecked_of_committed_tables` and
`PortInventory.holds_checked_of_committed_tables` hold by the lemmas below.

No module makes that instantiation yet: both theorems take free plans `keccakReads` and
`bigintReads`. A caller must pass `FamilyReadPlan.ofBatch` with each base's committed segments,
as Rust takes them from `family.segments.bases`. Only then are the exit's padding reads those of
the committed geometry. The soundness of the exit does not depend on it: the theorems hold for
every plan, so they hold at Rust's.
`crates/binary-jolt-verifier/src/stages/reduce/ports/reads.rs::ReadPlan::new`

* Rust builds a family's read plan from the family and the batch's class-link flag
  `!links.classes.is_empty()`. The family is a straddle family exactly when its lowering is
  one. Keccak and Xbigint lowerings never are.
* Rust weighs a Keccak or Xbigint family's RAM reads with the router's port prefix. That
  prefix comes from the router's gathers, coefficients and word-bit point. So the family's
  endpoints are the router's, whatever the port statement is.

## Main definitions

* `FamilyReadPlan.ofBatch`: the read plan of port `id`, with the class-link flag of the batch.

## Main statements

* `readPlanFollowsBatch_ofBatch`: that plan follows the batch.
* `linked_ofBatch_of_classLink`: a class link in the batch sets its flag.
* `straddle_ofBatch_keccak`, `straddle_ofBatch_bigint`: a Keccak or Xbigint plan is not a
  straddle plan.
* `RouterPrefix.registered_const`: endpoints read from the router prefix are the router's.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open Reduce.Ports.Ported (FamilyReadPlan PointerSegments RouterLink batchLinksClasses)
open BinaryJoltQed.Piop.Ports (PortId)

/-- **The read plan of port `id`, with the class-link flag of the batch.**

How to read it. `lowest` is the RAM's lowest byte address. `segments π` is the geometry of the
base of port `π`, and the plan's padding flag of `π` follows from it. The batch's links do not
carry these segments, so they are an input: the caller must pass the committed segments of each
base for the padding flags to be Rust's. The plan is a straddle plan
when `id` is a straddle family. The class-link flag is `batchLinksClasses links`, which is
Rust's `!links.classes.is_empty()`.

`batch/geometry.rs::PortContribution::project`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/reads.rs::ReadPlan::new`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/straddle.rs::StraddleReads::bind`,
`direction/straddle.rs::FamilyLowering::straddle_family` -/
def FamilyReadPlan.ofBatch {ports : ℕ} (id : PortId) (lowest : ℕ)
    (segments : Fin ports → PointerSegments) (links : List (Option RouterLink)) :
    FamilyReadPlan ports where
  lowest := lowest
  straddle := id.straddle?.isSome
  segments := segments
  linked := batchLinksClasses links

/-- **The read plan built from the batch follows the batch**, by definition. -/
theorem readPlanFollowsBatch_ofBatch {ports : ℕ} (id : PortId) (lowest : ℕ)
    (segments : Fin ports → PointerSegments) (links : List (Option RouterLink)) :
    ReadPlanFollowsBatch (FamilyReadPlan.ofBatch id lowest segments links) links :=
  rfl

/-- **A class link in the batch sets the flag of the plan built from it.** This gives the
premise `bigintLinked` of the port exit for that plan.

Why the premise is there. `mem`: the batch holds a class link, for example the class's own
`bigintClassLink`. -/
theorem linked_ofBatch_of_classLink {ports : ℕ} (id : PortId) (lowest : ℕ)
    (segments : Fin ports → PointerSegments) {links : List (Option RouterLink)} {registers : ℕ}
    (mem : some (RouterLink.classLink registers) ∈ links) :
    (FamilyReadPlan.ofBatch id lowest segments links).linked = true :=
  linked_of_classLink (readPlanFollowsBatch_ofBatch id lowest segments links) mem

/-- **A Keccak read plan is not a straddle plan.** This is the premise `keccakUnstraddled` of the
port exit.

`crates/binary-jolt-verifier/src/stages/reduce/ports/direction.rs::FamilyLowering::new` -/
theorem straddle_ofBatch_keccak {ports : ℕ} (sponge : Bool) (lowest : ℕ)
    (segments : Fin ports → PointerSegments) (links : List (Option RouterLink)) :
    (FamilyReadPlan.ofBatch (.keccak sponge) lowest segments links).straddle = false :=
  rfl

/-- **An Xbigint read plan is not a straddle plan.** This is the premise `bigintUnstraddled` of
the port exit.

`crates/binary-jolt-verifier/src/stages/reduce/ports/direction.rs::FamilyLowering::new` -/
theorem straddle_ofBatch_bigint {ports : ℕ} (flavour : Fin 10) (lowest : ℕ)
    (segments : Fin ports → PointerSegments) (links : List (Option RouterLink)) :
    (FamilyReadPlan.ofBatch (.bigint flavour) lowest segments links).straddle = false :=
  rfl

/-- **Endpoints read from the router prefix are the router's.** Take the family's endpoints to
be `router.endpoints id` at every port statement. Then the premises `keccakRegistered` and
`bigintRegistered` of the port exit hold by definition.

Why this is Rust's choice. Rust weighs the family's RAM reads with the router session's port
prefix. It builds that prefix from the router's gathers, coefficients and word-bit point only.

`crates/binary-jolt-verifier/src/verifier/lanes.rs::port_prefix` (Keccak),
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::port_prefix` (Xbigint),
`batch/pipeline.rs::PortWeights::evaluate` -/
theorem RouterPrefix.registered_const {S A : Type} (router : RouterPrefix) (id : PortId)
    (statement : A → S) (a : A) :
    (fun _ : S => router.endpoints id) (statement a) = router.endpoints id :=
  rfl

end BinaryJoltQed.Piop.Binary
