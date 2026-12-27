import BinaryJoltQed.Piop.Composition.Proofs.Reduction.ProjectedRead
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.ReadSeparation

/-!
# Uncorrected read claims for loads in use with no store table

Take a shape whose load table has a record in use and whose store family reserves no rank. Its
memory read has no port writer. A passing read then gives the corrected read claim only,
`ProjectedRead.Input.corrected`. The uncorrected claims, `ProjectedRead.Truth`, need one more
fact: the protected overlap of the port reads vanishes (`ProjectedRead.ZeroOverlap`).

That fact is fixed before any read draw. No protection challenge can supply it. It follows from
the sheets instead: the port reads see no native increment (`Memory.Read.PortReadsDisjoint`).
`CrossingRegistration.portReadsDisjoint_of_keys` derives that from the one-hot chunks, the lane
rows and the key links of the tables in use.

## Main results

* `zeroOverlap_of_portReadsDisjoint`: disjoint supports give a zero protected overlap.
* `zeroOverlap_of_keys`: the one-hot, lane-row and key-link identities give a zero overlap.
* `truth_of_keys`: with those identities, the corrected input of a passing read gives the
  uncorrected read claims.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.CrossingObligations

open Interactive Verifier Verifier.Transcript
open Router.Cycles (ConfiguredOracles)
open Reduce.Cycles (TableView)
open Reduce.Ports (occupiedFamilies)
open Memory.Read (ReadConfig ReadBits ReadInput PortHooks PortPlan PortReadsDisjoint)
open Constraints.Run (ListsProgram laneRow)
open Constraints.Run.Epoch1 (laneBase laneWitness)
open Protocol.Tables (OneHot)
open Straddle (KeyCycle TableKeyLinkAt linkCycleOf)
open Rv64i (Program)
open private Memory.Read.overlap from BinaryJoltQed.Piop.Memory.Read.Proofs.Projection

/-- **Disjoint supports give a zero protected overlap.** Let no port read meet a native store
increment. Then the protected overlap of the port reads is zero at every read draw.

Read the Lean as follows. `PortReadsDisjoint c h (b d) d` says each port read weight times each
native store increment is zero, at every key, bit and cycle. The overlap is a sum of such
products, after a multilinear extension in the bit index and a protection mask. Each summand is
therefore zero. The read input `r` enters only through its bit point `r.p`.
`crates/binary-jolt-verifier/src/stages/memory/read/verify.rs::RamProtection::draw` -/
theorem zeroOverlap_of_portReadsDisjoint (c : ReadConfig) (O : OracleBundle)
    (b : O.Data → ReadBits c) {plan : PortPlan} (h : PortHooks c O plan) (d : O.Data)
    (r : ReadInput c) (disjoint : PortReadsDisjoint c h (b d) d) :
    ProjectedRead.ZeroOverlap c O b h d r := by
  intro draws
  unfold Memory.Read.overlap
  refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  simp only [Protocol.EvalContext.mleAt, Finset.mul_sum, mul_assoc]
  refine Finset.sum_eq_zero fun bit _ => ?_
  rw [mul_left_comm, mul_left_comm (h.readTable draws i d k j), disjoint draws i k bit j,
    mul_zero, mul_zero]

variable {a : Admitted} {o : ConfiguredOracles a} {v : TableView a o.bundle} {p : Placement v}

/-- **The sheet identities give a zero protected overlap.** Let the chunks be one-hot and the
lane rows hold. Let every occupied table in use pass its key link. Then the protected overlap of the
memory read is zero.

The premises are those of `CrossingRegistration.portReadsDisjoint_of_keys`. `listed` places the
program in the public rows. `hot` and `lanes` are the one-hot chunks and the lane rows on the
plan's trace. `keys` is the key word of each cycle, as `route` states. `origin` is the key link
of each occupied table with a record in use. The statement holds for every plan, with or without
a port writer. It matters for a plan without one.
`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamPortPlan::accessors` -/
theorem zeroOverlap_of_keys (plan : Native o p) (y : CycleResult plan.host plan.source.links p)
    (d : o.bundle.Data) {prog : Program}
    (listed : ListsProgram plan.program.configuration prog a.lowestAddress.toBitVec
      plan.program.pub)
    (hot : ∀ j, ∀ c ∈ Protocol.Layout.bytecodeChunks a.widths,
      OneHot (plan.trace d j) c.1 c.2)
    (lanes : ∀ j, Lane.Holds (laneWitness (plan.rows d) (plan.trace d) a.widths
      plan.program.pub plan.program.configuration a.lowestAddress.toBitVec j))
    (keys : ℕ → KeyCycle)
    (route : ∀ j : Fin (2 ^ a.logT), keys j.val =
      (linkCycleOf plan.program.configuration
        (laneRow plan.program.configuration (plan.trace d) a.widths plan.program.pub j)
        (laneBase (plan.rows d) (plan.trace d) a.widths plan.program.pub j)
        (Protocol.laneParts (plan.trace d) a.widths j)).key)
    (origin : ∀ f ∈ occupiedFamilies (portGeometry p.frame),
      let t := (plan.tables d f).table
      0 < t.census.live → ∀ α b u, TableKeyLinkAt a.logT t keys α b u) :
    ProjectedRead.ZeroOverlap (readConfig plan.program) o.bundle plan.trace
      (readHooks (geometry := portGeometry p.frame) plan.program
        ((Crossings.fromRouter y.after).sources plan.source.records))
      d (y.reads plan.program).toInput :=
  zeroOverlap_of_portReadsDisjoint _ _ _ _ _ _
    (CrossingRegistration.portReadsDisjoint_of_keys plan y d listed hot lanes keys route origin)

/-- **The corrected input gives the uncorrected read claims.** Under the premises of
`zeroOverlap_of_keys`, the input facts of a passing memory read give `ProjectedRead.Truth`.

`input` is the second conclusion of `ProjectedRead.checked_reservations`. With no port writer,
that conclusion fixes only the corrected read claim. Its field `recover` turns a zero overlap
into the uncorrected claims. This is the step that loads in use with no store table need. With a
store table or only idle tables, `checked_reservations` gives `Truth` directly.
`crates/binary-jolt-verifier/src/stages/memory/read/ports.rs::RamReadPorts::read_memory` -/
theorem truth_of_keys (plan : Native o p) (y : CycleResult plan.host plan.source.links p)
    (d : o.bundle.Data) {prog : Program}
    (listed : ListsProgram plan.program.configuration prog a.lowestAddress.toBitVec
      plan.program.pub)
    (hot : ∀ j, ∀ c ∈ Protocol.Layout.bytecodeChunks a.widths,
      OneHot (plan.trace d j) c.1 c.2)
    (lanes : ∀ j, Lane.Holds (laneWitness (plan.rows d) (plan.trace d) a.widths
      plan.program.pub plan.program.configuration a.lowestAddress.toBitVec j))
    (keys : ℕ → KeyCycle)
    (route : ∀ j : Fin (2 ^ a.logT), keys j.val =
      (linkCycleOf plan.program.configuration
        (laneRow plan.program.configuration (plan.trace d) a.widths plan.program.pub j)
        (laneBase (plan.rows d) (plan.trace d) a.widths plan.program.pub j)
        (Protocol.laneParts (plan.trace d) a.widths j)).key)
    (origin : ∀ f ∈ occupiedFamilies (portGeometry p.frame),
      let t := (plan.tables d f).table
      0 < t.census.live → ∀ α b u, TableKeyLinkAt a.logT t keys α b u)
    (input : ProjectedRead.Input (readConfig plan.program) o.bundle plan.trace
      (readHooks (geometry := portGeometry p.frame) plan.program
        ((Crossings.fromRouter y.after).sources plan.source.records))
      d (y.reads plan.program).toInput
      (fun _ => (slotTarget (portGeometry p.frame) y.fields).getD 0)) :
    ProjectedRead.Truth plan y d :=
  (input.recover (zeroOverlap_of_keys plan y d listed hot lanes keys route origin)).1

end BinaryJoltQed.Piop.Composition.Epoch1.CrossingObligations
