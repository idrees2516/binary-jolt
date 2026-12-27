import Batteries.Tactic.OpenPrivate
import BinaryJoltQed.Piop.Composition.Epoch1.Sound.Reserved.Proofs.Slots.CrossingSources
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.ProviderAgreement
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.ReaderHost
import BinaryJoltQed.Piop.Composition.Proofs.Reduction.TerminalKeys
import BinaryJoltQed.Piop.Integer.Bridge.Proofs.Statements.Join

/-!
# The native terminal of the reserved join

Each part of a successful split belongs to M or to the crossing provider.
The native terminal also checks the five router folds.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.MemberSources

open Interactive Protocol Verifier Verifier.Transcript Router.Cycles Integer.Bridge
open CrossingRegistration CrossingRegistration.IntegerHost
open EvalContext (slice mleAt)
open private IntegerHost.opening IntegerHost.routers from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.IntegerHost
open private Native.scalar_term Native.joined_part Native.scalar_only Native.load_cell Native.store_cell from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.ProviderAgreement
open private Placed.entry_sample from
  BinaryJoltQed.Piop.Composition.Proofs.Reduction.PlacedRoutes
open private bridge_mle from
  BinaryJoltQed.Piop.Composition.Proofs.Interfaces
open private extend_constant from
  BinaryJoltQed.Piop.Router.Cycles.Proofs.OpeningValues

variable {B : OracleBundle} {b : BridgeView B} {p : Placement (committedTable b)}
    (front : IntegerLayout p) (fit : BridgeShape p)

/-- Router terminal agreement extends to the checked cycle batch with the providers. The
premise `routers` is the terminal agreement of the router batch. The conclusion is terminal
agreement of the checked batch of the integer source. Each part of a successful split belongs
either to M or to the common crossing provider. The native terminal also checks the five
router folds. -/
theorem terminal (pointer : ℕ → ℕ) (route : Straddle.Family → ℕ → ℕ)
    (cov : Coverage b) (xs : Selections p.frame)
    (routers : (IntegerHost.routers b p (CoveredCycles.gathers front pointer route cov xs)).toMemberBatch.TerminalAgrees) :
    let src := CoveredCycles.integer front fit pointer route cov xs
    (src.checked.checkedBatch.batch.withHosted b.admitted none).TerminalAgrees := by
  intro src
  let gs := CoveredCycles.gathers front pointer route cov xs
  refine src.checked.checkedBatch_terminal routers ?_
  intro _ linked point opening d reported pair mem
  let input := inputOf b.admitted p.frame gs linked.statement
  change opening = IntegerHost.opening b p input point d at reported
  subst opening
  let sources := Placed.fixed p b.bytecode route
  let reg := register (fromM front pointer cov) sources xs
  obtain ⟨provider, bits⟩ := Native.joined_part (domain := ⟨b.logT⟩)
    (exit := (families p.frame).exitShape) reg linked.statement pair mem
  let weights := gatherWeight b.registration b.live cov.membershipPoint cov.coefficients
  change pair.1 ∈ mProvider b weights cov.gatherValues pointer ::
    (Join.crossingScalar (xs.load.entry sources) (xs.store.entry sources)).toList at provider
  rw [bits]
  rcases List.mem_cons.mp provider with first | last
  · rw [first]
    exact integer_sources front fit pointer cov input point d
      (IntegerHost.opening b p input point d).cells.base.ramRead
  · rw [Native.scalar_only _ _ _ last]
    exact crossing_sources p route xs input point d
      (IntegerHost.opening b p input point d).cells.base.ramRead

end BinaryJoltQed.Piop.Composition.Epoch1.ReservedExtraction.MemberSources
