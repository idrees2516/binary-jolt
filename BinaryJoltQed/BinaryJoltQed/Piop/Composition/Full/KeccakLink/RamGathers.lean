import BinaryJoltQed.Piop.Keccak.Link.Proofs.RamDraw
import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.KeccakExchanges

/-!
# The Keccak RAM gathers at their ledger row

After the native chain, the verifier draws one coefficient per Keccak RAM endpoint and registers
the two RAM gathers; the slot batch checks later that all gathers sum to zero
(`crates/binary-jolt-verifier/src/stages/link/keccak.rs:131`, `RoutedClaims::register_ram`).
`Piop.Keccak.Link.ramGathers_checked` certifies the draw at the error $1/q$. This file prices
that error by the draw's ledger row, `KeccakShape.ramEvents`, so the certificate composes with
the rest of the schedule by concatenating rows (`AddonCall.checkedAt_step`).

## Main definitions

* `keccakRamDraw`: the draw as a script that outputs the coefficients.

## Main statements

* `ramEvents_rootError`: the ledger row charges $1/q$ at the draw.
* `keccakRamDraw_checked`: the draw is certified at its ledger row, from "every endpoint closes"
  to "the router's sum closes at the drawn coefficients".
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak.Link

open Interactive Interaction
open scoped ENNReal
open Ledger.Full (KeccakShape)
open Verifier.Transcript (F128)
open VirtualOperands (RecordTable)
open Router.Slots (Checked)
open Router.Slots.Virtual (RamSources)
open Composition.Full (ledgerError keccakRamProtocolSpec)

/-- **The ledger row of the RAM draw charges $1/q$.** It is one plain draw of a linear group,
at loss one.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs:181` (`read_body`) -/
theorem ramEvents_rootError (keccak : KeccakShape) :
    ledgerError keccak.ramEvents (keccakRamProtocolSpec (2 + keccak.partitions.length))
      ⟨.inl ⟨⟩, rfl⟩ = (Fintype.card F128 : ℝ≥0∞)⁻¹ := by
  have wide : ¬ Subsingleton (Fin (2 + keccak.partitions.length) → F128) := fun h =>
    zero_ne_one (congrFun (h.elim (fun _ => 0) fun _ => 1) ⟨0, by omega⟩)
  rw [ledgerError, ite_eq_right (by exact wide)]
  change ((Composition.Full.ledgerNodes keccak.ramEvents)[0]?.map (·.charge.error)).getD ⊤ = _
  obtain ⟨m, hm⟩ : ∃ m, 2 + keccak.partitions.length = m + 1 :=
    ⟨keccak.partitions.length + 1, by omega⟩
  simp only [Composition.Full.ledgerNodes, KeccakShape.ramEvents, Ledger.Full.plainLinear, hm]
  change ((1 : ℕ) : ℝ≥0∞) / (Fintype.card F128 : ℝ≥0∞) = _
  rw [Nat.cast_one, one_div]

/-- **The RAM draw as a script.** The verifier draws one coefficient per endpoint and outputs
them; it keeps the committed data.
`crates/binary-jolt-verifier/src/bitz/bridge/ports.rs:192-197` (`register_port_gathers_with`) -/
def keccakRamDraw (bundle : OracleBundle) (count : ℕ) :
    Choreo .oracle (.base bundle) bundle Unit Unit (Fin count → F128)
      (keccakRamProtocolSpec count) :=
  .challenge _ fun c => Choreo.done c (OracleMap.id bundle)

/-- **The Keccak RAM draw is certified at its ledger row.** If some RAM endpoint does not close,
the router's sum closes at the drawn coefficients for at most a $1/q$ share of them, the charge
of `KeccakShape.ramEvents` at the draw.

The end state `RamGathersClose` is not checked by the draw itself: the slot batch checks it
(`crates/binary-jolt-verifier/src/bitz/bridge/ports.rs:177`, `register_port_gathers`). -/
theorem keccakRamDraw_checked {bundle : OracleBundle} (logT : ℕ) (keccak : KeccakShape)
    (tables : Fin keccak.partitions.length → RecordTable) (low : Fin keccak.low → F128)
    (outputs : NativeOutputs keccak) (r : RamOpenings keccak) (sources : RamSources bundle)
    (data : bundle.Data) (other : F128) :
    Checked (keccakRamDraw bundle (ramEndpoints keccak tables low outputs r).length) data
      (∀ e ∈ ramEndpoints keccak tables low outputs r, e.residual sources data = 0)
      (fun c d => RamGathersClose logT sources d (ramEndpoints keccak tables low outputs r)
        other c)
      (ledgerError keccak.ramEvents
        (keccakRamProtocolSpec (ramEndpoints keccak tables low outputs r).length)) := by
  have price := ramEvents_rootError keccak
  rw [← ramEndpoints_length keccak tables low outputs r] at price
  refine ramGathers_checked logT keccak tables low outputs r sources data other price
    fun c => ?_
  by_cases close : RamGathersClose logT sources data (ramEndpoints keccak tables low outputs r)
    other c
  · exact Checked.of_holds close
  · exact Checked.impossible fun _ h => close h

end BinaryJoltQed.Piop.Keccak.Link
