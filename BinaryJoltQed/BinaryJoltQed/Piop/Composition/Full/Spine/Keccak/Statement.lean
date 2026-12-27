import BinaryJoltQed.Piop.Composition.Full.Spine.Keccak.Native
import BinaryJoltQed.Piop.Composition.Full.Interface.Addon.KeccakNative
import BinaryJoltQed.Piop.Keccak.Link.Proofs.TopDraw

/-!
# The routing and the statement of the native Keccak chain, certified at their ledger rows

The native Keccak chain starts with two draws around one message
(`crates/binary-jolt-verifier/src/stages/link/keccak/stream.rs:252-263`, `Routing::verify_stream`).
The verifier draws the low instance coordinates (`Routing::joint`,
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:539`). The prover sends each partition's
output lanes and flags, and the verifier draws the partition coordinate
(`Routing::read_statement`, `crates/binary-jolt-verifier/src/stages/link/keccak/stream.rs:265`;
`Routing::native_statement`, `crates/binary-jolt-verifier/src/stages/link/keccak.rs:196`). The
GKR then starts from the native statement at the instance point `(low, top)`.

The certificate starts from "the viewed tables are a Keccak trace on the written lanes"
(`WrittenChainHolds`): the segments link, and the last segment's end agrees with the output
table on the lanes each partition writes, the only lanes the RAM reads. If they are not, every
corner agrees at `low` only after a bad `low` (a share $L/q$, `cornersAgree_prob`). After a good
`low`, the native statement's segment part with true written lanes holds only after a bad `top`
(a share $T/q$, `segmentsHold_prob`): the prover fixes every partition's lanes before the draw,
so it cannot offset one partition's error by another's. The ledger charges the low draw $2L/q$
and the top draw $2T/q$ (`GroupKind.doublePoint`: the point also enters a second error event), so
the bounds fit the rows.

## Main definitions

* `routingStep`, `statementStep`: the low draw, then the outputs and the top draw.

## Main statements

* `routingStep_checked`: the low draw is certified at the routing row.
* `statementStep_checked`: the outputs and the top draw are certified at the statement rows.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine

open Interactive Interaction
open Router.Slots (Checked)
open Verifier.Transcript (F128)
open Piop.Keccak (Params LanesHold keccakTables uniformProb prob_uniform uniformProb_mono)
open Piop.Keccak.Link (NativeOutputs gkrShape nativeStatement low_add_top CornersAgree
  WrittenChainHolds cornerWidth writtenActual cornersAgree_prob segmentsHold_prob)
open Ledger.Full (KeccakShape)
open scoped ENNReal

variable {O : OracleBundle} (keccak : KeccakShape)

/-- **The low draw.** The verifier draws the low instance coordinates and outputs them.
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:534` (`Routing::joint`) -/
def routingStep :
    Choreo .oracle (.base O) O Unit Unit (Fin keccak.low → F128)
      (keccakRoutingProtocolSpec keccak) :=
  .challenge _ fun low => Choreo.done low (OracleMap.id O)

/-- **The outputs and the top draw.** The prover sends the partitions' outputs (`honestOutputs`
gives the honest ones), and the verifier draws the partition coordinate.
`crates/binary-jolt-verifier/src/stages/link/keccak/stream.rs:265` (`Routing::read_statement`) -/
def statementStep (low : Fin keccak.low → F128)
    (honestOutputs : (Fin keccak.low → F128) → O.Data → NativeOutputs keccak) :
    Choreo .oracle (.base O) O Unit Unit (NativeOutputs keccak × (Fin keccak.top.toNat → F128))
      (keccakStatementProtocolSpec keccak) :=
  Choreo.sendDet (NativeOutputs keccak) (fun _ d => ⟨honestOutputs low d, ()⟩) fun outputs =>
    .challenge _ fun top => Choreo.done (outputs, top) (OracleMap.id O)

/-- The low draw has at least one coordinate: the instance exponent is at least nine and the
partition coordinate takes at most one. -/
theorem low_pos : 0 < keccak.low := by
  have sum := low_add_top keccak
  have nine := Piop.Keccak.Link.nine_le_instanceLog keccak
  have one : keccak.top.toNat ≤ 1 := by cases keccak.top <;> decide
  omega

/-- **The routing row charges $2L/q$**: one phase of a double point of $L$ coordinates.
`crates/binary-jolt-verifier/src/grinding/phase.rs:201` (`loss`) -/
theorem routingEvents_rootError :
    ledgerError keccak.routingEvents (keccakRoutingProtocolSpec keccak) ⟨.inl ⟨⟩, rfl⟩ =
      ((2 * keccak.low : ℕ) : ℝ≥0∞) / Fintype.card F128 := by
  have wide : ¬ Subsingleton (Fin keccak.low → F128) := fun h =>
    zero_ne_one (congrFun (h.elim (fun _ => 0) fun _ => 1) ⟨0, low_pos keccak⟩)
  rw [ledgerError, ite_eq_right (by exact wide)]
  change ((ledgerNodes keccak.routingEvents)[0]?.map (·.charge.error)).getD ⊤ = _
  obtain ⟨m, hm⟩ : ∃ m, keccak.low = m + 1 := ⟨keccak.low - 1, by have := low_pos keccak; omega⟩
  simp only [ledgerNodes, KeccakShape.routingEvents, hm]
  rfl

/-- **The statement row charges the top draw at least $T/q$.** With two partitions the row is a
double point of one coordinate, $2/q$. With one partition the draw has no coordinate and no row.
`crates/binary-jolt-verifier/src/grinding/phase.rs:201` (`loss`) -/
theorem statement_topError_le (outputs : NativeOutputs keccak) :
    (keccak.top.toNat : ℝ≥0∞) / Fintype.card F128 ≤
      errChild oracleRoles
        (ledgerError keccak.statementEvents (keccakStatementProtocolSpec keccak)) outputs
        ⟨.inl ⟨⟩, rfl⟩ := by
  rcases Bool.eq_false_or_eq_true keccak.top with htop | htop
  · have wide : ¬ Subsingleton (Fin keccak.top.toNat → F128) := by
      rw [htop]
      exact fun h => zero_ne_one (congrFun (h.elim (fun _ => 0) fun _ => 1) ⟨0, by decide⟩)
    simp only [errChild, ledgerError]
    rw [ite_eq_right (by exact wide)]
    change _ ≤ ((ledgerNodes keccak.statementEvents)[drawWidth oracleRoles
      (OraclePos.message (NativeOutputs keccak)) + 0]?.map (·.charge.error)).getD ⊤
    have one : (keccak.top.toNat : ℝ≥0∞) = ((1 : ℕ) : ℝ≥0∞) := by rw [htop]; rfl
    have row : ((ledgerNodes keccak.statementEvents)[0]?.map (·.charge.error)).getD ⊤ =
        ((2 * 1 : ℕ) : ℝ≥0∞) / Fintype.card F128 := by
      simp only [ledgerNodes, KeccakShape.statementEvents, htop, ite_true]
      rfl
    rw [drawWidth_message, Nat.add_zero, row, one]
    gcongr
    norm_num
  · have zero : (keccak.top.toNat : ℝ≥0∞) = 0 := by rw [htop]; rfl
    rw [zero, ENNReal.zero_div]
    exact zero_le

/-- **The low draw is certified at the routing row.** If the tables viewed from `d` are not a
Keccak trace on the written lanes (`WrittenChainHolds`), every corner agrees at the low draw for
at most a share $L/q$ of draws, within the row's $2L/q$ (`cornersAgree_prob`). Distinct words
must have distinct packed values (`Params.WordsInjective`).
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:534` (`Routing::joint`) -/
theorem routingStep_checked (params : Params F128) (hwords : params.WordsInjective)
    (view : OracleMap O (keccakTables (gkrShape keccak) F128)) (d : O.Data) :
    Checked (routingStep (O := O) keccak) d (WrittenChainHolds keccak (view.f d))
      (fun low d' => CornersAgree params keccak (view.f d') low)
      (ledgerError keccak.routingEvents (keccakRoutingProtocolSpec keccak)) := by
  refine Checked.draw (fun low => CornersAgree params keccak (view.f d) low) (fun broken => ?_)
    fun low => ?_
  · rw [prob_uniform, routingEvents_rootError]
    refine le_trans (cornersAgree_prob params hwords _ broken) ?_
    gcongr
    omega
  · by_cases h : CornersAgree params keccak (view.f d) low
    · exact Checked.of_holds h
    · exact Checked.impossible fun _ post => h post

/-- **The outputs and the top draw are certified at the statement row.** After a low draw at
which some corner disagrees, whatever outputs the prover sent, the native statement's segment
part at `(low, top)` holds with every claimed written lane equal to the output table's at `low`
for at most a share $T/q$ of top draws (`segmentsHold_prob`), within the row's $2T/q$. The
prover's outputs are fixed before the draw, so an error in one partition's lane cannot be offset
by an error in another's. With one partition there is no draw and the bound is zero.
`crates/binary-jolt-verifier/src/stages/link/keccak/stream.rs:265` (`Routing::read_statement`),
`crates/binary-jolt-verifier/src/stages/link/keccak.rs:208-217` (`Routing::native_statement`) -/
theorem statementStep_checked (params : Params F128)
    (view : OracleMap O (keccakTables (gkrShape keccak) F128)) (low : Fin keccak.low → F128)
    (honestOutputs : (Fin keccak.low → F128) → O.Data → NativeOutputs keccak) (d : O.Data) :
    Checked (statementStep keccak low honestOutputs) d (CornersAgree params keccak (view.f d) low)
      (fun r d' => (nativeStatement keccak low r.2 r.1).SegmentsHold params (view.f d').start ∧
        LanesHold (cornerWidth keccak) r.1.lanes (writtenActual params keccak low) (view.f d'))
      (ledgerError keccak.statementEvents (keccakStatementProtocolSpec keccak)) := by
  refine Checked.message fun outputs => ?_
  refine Checked.draw (fun top => (nativeStatement keccak low top outputs).SegmentsHold params
      (view.f d).start ∧
    LanesHold (cornerWidth keccak) outputs.lanes (writtenActual params keccak low) (view.f d))
    (fun broken => ?_) fun top => ?_
  · rw [prob_uniform]
    refine le_trans ?_ (statement_topError_le keccak outputs)
    by_cases written :
        LanesHold (cornerWidth keccak) outputs.lanes (writtenActual params keccak low) (view.f d)
    · exact le_trans (uniformProb_mono fun _ h => h.1)
        (segmentsHold_prob params (view.f d) low outputs broken written)
    · refine le_trans (uniformProb_mono (Q := fun _ : Fin keccak.top.toNat → F128 => False)
        fun _ h => (written h.2).elim) ?_
      simp [uniformProb]
  · by_cases h : (nativeStatement keccak low top outputs).SegmentsHold params (view.f d).start ∧
        LanesHold (cornerWidth keccak) outputs.lanes (writtenActual params keccak low) (view.f d)
    · exact Checked.of_holds h
    · exact Checked.impossible fun _ post => h post

end BinaryJoltQed.Piop.Composition.Full.Spine
