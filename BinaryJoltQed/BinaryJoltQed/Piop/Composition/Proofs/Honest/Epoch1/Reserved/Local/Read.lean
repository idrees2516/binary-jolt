import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Decode
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Fold
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Gate
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.IO
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Prepare
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Writes

/-!
# Memory input at the supported cycle return

The cycle return fixes the native cells and selects the slot output whose
memory field supplies the target. Protection and output checks use the
same crossing history as both of these reports.
-/

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalRead

open Interactive Verifier Verifier.Transcript Router.Cycles Integer.Bridge
open CrossingRegistration CrossingRegistration.IntegerHost
open CoveredCycles Router.Slots.Virtual
open private LocalPrepare.claims from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Prepare
open private LocalGate.separate from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Gate
open private LocalWrites.read_input from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Writes
open private LocalFold.reads from
  BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Reserved.Local.Fold

variable {B : OracleBundle} {b : BridgeView B} {p : Placement (committedTable b)}
    (front : IntegerLayout p) (fit : BridgeShape p) (π : ℕ → ℕ)
    (ρ : UnreservedVerifier.Route) (cov : Coverage b) (xs : Selections p.frame)

/-- The four native values, port target and two public checks all hold at
the actual bit and cycle points, before the read draws. -/
private theorem input (out : Result front π ρ cov xs) (d : B.Data)
    (truth : (out, d) ∈ configuredHonestOutputLanguage (routing p)
      (families p.frame).exitShape (gathers front π ρ cov xs))
    (count : Native.Counted (domain := ⟨b.logT⟩) (exit := (families p.frame).exitShape)
      (gathers front π ρ cov xs) out)
    {prog : Rv64i.Program}
    (listed : Constraints.Run.ListsProgram b.bytecode.configuration prog
      b.admitted.lowestAddress.toBitVec b.bytecode.pub)
    (scope : b.bytecode.configuration.InScope = true)
    (valid : Constraints.Run.Epoch1.StraddleRecordsHold b.bytecode.configuration b.admitted.widths
      (fieldTable (Placed.trace p d)) (Placed.rows p d) b.bytecode.pub)
    (hot : Protocol.ChunksOneHot b.admitted.widths (fieldTable (Placed.trace p d)))
    (lanes : ∀ j, Lane.Holds (Constraints.Run.Epoch1.laneWitness (Placed.rows p d)
      (Placed.trace p d) b.admitted.widths b.bytecode.pub b.bytecode.configuration
      b.admitted.lowestAddress.toBitVec j))
    (keep : Constraints.Run.Epoch1.ProtectionHolds b.admitted.widths (fieldTable (Placed.trace p d))
      (Placed.rows p d) b.bytecode.pub b.admitted.protectedWords)
    (output : Constraints.Run.Epoch1.OutputsAgree b.admitted.widths (fieldTable (Placed.trace p d))
      (Placed.rows p d) b.bytecode.pub) :
    let m := joined front fit π ρ cov xs
    let h := m.toJoinHost
    let i := integer front fit π ρ cov xs
    let s := i.checked
    let g := portGeometry p.frame
    CrossingWeight.Decode s d →
    ∀ y : CycleResult h s.links p,
      (∃ tr, CycleSupport.Fields s out d tr y.result) →
      let src := (Crossings.fromRouter y.after).sources s.records
      Memory.Read.ConfiguredInputHolds (readConfig s.native) s.trace
        (readHooks (geometry := g) s.native src) (y.reads s.native).toInput
        (fun _ => (slotTarget g y.fields).getD 0) d := by
  intro m h i s g dec y fields
  have actual := LocalPrepare.claims m i out d y fields
  have link : y.after.output.linked.statement = out := by
    rw [y.same]
    exact fields.choose_spec.1
  refine LocalWrites.read_input front fit π ρ cov xs d keep output y actual.1.1
    (LocalGate.separate s y d listed scope valid hot lanes) ?_
  exact LocalFold.reads front fit π ρ cov xs d y (by rw [link]; exact truth)
    (by rw [link]; exact count) hot dec

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedCompleteness.LocalRead
