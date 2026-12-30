import ArkLib.Data.CodingTheory.ProximityGenerator.ZeroEvading
import BinaryJoltQed.Piop.Integer.Bridge.Defs.Records
import BinaryJoltQed.Piop.Integer.Bridge.Proofs.Cube
import BinaryJoltQed.Piop.Stages.M.Bridge.Register

/-!
# The discrepancies of coverage registration

Coverage registration (`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs:86-134`,
`RegisteredCoverage::register`) leaves one claim per endpoint and the `Advice` and `Imm`
membership claims at the membership point $\tau$. Each claim has a *discrepancy*, its claimed
value minus its weighted claim on its virtual source. An endpoint's discrepancy does not depend on
$\tau$. The `Advice` and `Imm` discrepancies at $\tau$ are the multilinear extensions at $\tau$ of
the per-record membership errors, so a failed membership leaves a nonzero multilinear polynomial
in $\tau$, which vanishes at a uniform point with probability at most $m/q$. A gather's
discrepancy is the combination, with the gather coefficients, of the discrepancies of its
source's claims.

The statements read the registration through `RegisterView`; the bridge's coverage proofs use
them at `RegisterView.ofBridge`. For the bridge, the prefix gather polynomial of each source sums
over the word-bit cube to its gather's weighted claim, because the bridge defines each virtual
source from the trace and each gather weight vanishes off the live records.

## Main statements

* `RegisterView.claimsHold_of_endpoints_of_membership`: true endpoints and class membership make
  every registered claim true at every membership point.
* `RegisterView.prob_claimError_eq_zero_le`: from a false endpoint or a failed membership, every
  discrepancy vanishes at a uniform membership point with probability at most $m/q$.
* `RegisterView.gatherValue_sub_virtualClaim`: a gather's discrepancy is the coefficients'
  combination of its source's claim discrepancies.
* `Integer.Bridge.gatherWeight_onLive`: every gather weight of the bridge vanishes off the live
  records.
* `Integer.Bridge.prefixGatherSummand_degreeOf_le`, `Integer.Bridge.cubeSum_prefixGatherSummand`:
  each prefix gather polynomial has degree at most two in each word bit and sums over the
  word-bit cube to its gather's weighted claim.
* `Integer.Bridge.multilinearAt_pushedWeightTable`: when the direct digit products extend the
  pointer indicators, a pushed weight at the cycle point is its record sum over the digit
  products.
* `Integer.Bridge.record_input_of_identities`: with the pointer identities, the trace facts give
  a true record preparation input.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages.M

open Interactive OracleComp CoreDefinitions ProbabilityTheory
open Verifier.Transcript (F128)
open Integer (multilinearAt cubeWeight)
open Integer.Bridge (wordBits rawField virtualClaim registeredSource registeredWeight
  registeredValue gatherWeight gatherValue bitPacking liveMass liveMass_eq_sum
  adviceMembershipWeight immMembershipWeight adviceMembershipValue immMembershipValue)
open scoped ENNReal ProbabilityTheory

variable {O : OracleBundle} (view : RegisterView O) (data : O.Data)
  (values : Fin view.endpointCount → F128) (point : Fin view.logRecords → F128)

/-- The advice error of each record: the live indicator minus the virtual advice bit.
`crates/binary-jolt-verifier/src/bitz/bridge/classes.rs:32-42` (`membership_at`) -/
def RegisterView.adviceError (i : Fin (2 ^ view.logRecords)) : F128 :=
  if i.val < view.live then
    1 - view.virtualSource view.registration.adviceSource data i ⟨0, Nat.two_pow_pos _⟩
  else 0

/-- The immediate error of each record: the class code minus the packed virtual word.
`crates/binary-jolt-verifier/src/bitz/bridge/classes.rs:32-42` (`membership_at`) -/
def RegisterView.immediateError (i : Fin (2 ^ view.logRecords)) : F128 :=
  if i.val < view.live then
    rawField (view.registration.recordCode i) -
      ∑ bit, bitPacking bit * view.virtualSource view.registration.immSource data i bit
  else 0

/-- The discrepancy of each registered claim at the membership point: its claimed value minus
its weighted claim on its virtual source. -/
def RegisterView.claimError (claim : Fin (view.endpointCount + 2)) : F128 :=
  registeredValue view.registration view.live point values claim -
    virtualClaim (registeredWeight view.registration view.live point claim)
      (view.virtualSource (registeredSource view.registration claim) data)

/-- The registered claims hold exactly when every discrepancy is zero. -/
theorem RegisterView.claimsHold_iff_claimError_eq_zero : view.ClaimsHold data values point ↔
    view.claimError data values point = 0 :=
  ⟨fun h => funext fun claim => sub_eq_zero.mpr (h claim),
    fun h claim => sub_eq_zero.mp (congrFun h claim)⟩

/-- Class membership holds exactly when both per-record error tables vanish. -/
theorem RegisterView.membershipHolds_iff_errors_eq_zero :
    view.MembershipHolds data ↔ view.adviceError data = 0 ∧ view.immediateError data = 0 := by
  constructor
  · intro h
    constructor <;> funext i <;> by_cases hi : i.val < view.live
    · simp only [adviceError, ite_eq_left hi, (h i hi).1, sub_self, Pi.zero_apply]
    · simp [adviceError, hi]
    · simp [immediateError, hi, (h i hi).2]
    · simp [immediateError, hi]
  · rintro ⟨ha, hi⟩ i h
    have a := congrFun ha i
    have b := congrFun hi i
    simp only [adviceError, immediateError, ite_eq_left h, Pi.zero_apply, sub_eq_zero] at a b
    exact ⟨a.symm, b.symm⟩

/-- The advice weight selects bit zero of each live record, so the `Advice` discrepancy is the
multilinear extension of the advice errors at the membership point. -/
theorem RegisterView.claimError_advice :
    view.claimError data values point (Fin.natAdd view.endpointCount 0) =
      multilinearAt point (view.adviceError data) := by
  simp only [claimError, registeredValue, registeredWeight, registeredSource, Fin.append_right,
    Matrix.cons_val_zero, adviceMembershipValue, liveMass_eq_sum point view.live_le,
    virtualClaim, multilinearAt, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.val < view.live
  · rw [Fintype.sum_eq_single (⟨0, Nat.two_pow_pos _⟩ : Fin (2 ^ wordBits))]
    · simp [adviceMembershipWeight, adviceError, hi, mul_sub]
    · intro bit hbit
      have hne : bit.val ≠ 0 := fun h => hbit (Fin.ext h)
      simp [adviceMembershipWeight, hne]
  · simp [adviceMembershipWeight, adviceError, hi]

/-- The immediate weight packs each live word, so the `Imm` discrepancy is the multilinear
extension of the immediate errors at the membership point. -/
theorem RegisterView.claimError_immediate :
    view.claimError data values point (Fin.natAdd view.endpointCount 1) =
      multilinearAt point (view.immediateError data) := by
  simp only [claimError, registeredValue, registeredWeight, registeredSource, Fin.append_right,
    Matrix.cons_val_one, Matrix.cons_val_zero, immMembershipValue, virtualClaim, multilinearAt,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.val < view.live <;>
    simp [immMembershipWeight, immediateError, hi, mul_sub, Finset.mul_sum, mul_assoc]

/-- An endpoint's discrepancy does not depend on the membership point. -/
theorem RegisterView.claimError_endpoint (e : Fin view.endpointCount) :
    view.claimError data values point (Fin.castAdd 2 e) =
      values e - virtualClaim (view.registration.endpointWeight e)
        (view.virtualSource (view.registration.endpointSource e) data) := by
  simp only [claimError, registeredValue, registeredWeight, registeredSource, Fin.append_left]

/-- **True endpoints and class membership make every registered claim true** at every membership
point. -/
theorem RegisterView.claimsHold_of_endpoints_of_membership
    (endpoints : view.EndpointsHold values data) (membership : view.MembershipHolds data) :
    view.ClaimsHold data values point := by
  obtain ⟨ha, hi⟩ := (view.membershipHolds_iff_errors_eq_zero data).mp membership
  refine (view.claimsHold_iff_claimError_eq_zero data values point).mpr (funext fun claim => ?_)
  refine Fin.addCases (fun e => ?_) (fun index => ?_) claim
  · rw [claimError_endpoint]
    exact sub_eq_zero.mpr (endpoints e)
  · fin_cases index
    · refine (view.claimError_advice data values point).trans ?_
      rw [ha]
      simp [multilinearAt]
    · refine (view.claimError_immediate data values point).trans ?_
      rw [hi]
      simp [multilinearAt]

/-- A nonzero table's multilinear extension vanishes at a uniform point with probability at most
$n/q$ (Schwartz–Zippel for multilinear polynomials). -/
theorem prob_multilinearAt_eq_zero_le {n : ℕ} (t : Fin (2 ^ n) → F128) (ht : t ≠ 0) :
    Pr{let p ← $ᵗ (Fin n → F128)}[multilinearAt p t = 0] ≤
      (n : ℝ≥0∞) / Fintype.card F128 := by
  have h : t ∘ finFunctionFinEquiv ≠ 0 := by
    intro hzero
    apply ht
    funext i
    simpa using congrFun hzero (finFunctionFinEquiv.symm i)
  simp_rw [← Integer.Bridge.eval_tableExtension, Integer.Bridge.tableExtension_eq_MLE,
    ← dotProduct_eqGenerator]
  exact prob_dotProduct_eqGenerator_eq_zero_le _ h

/-- **From a false endpoint or a failed membership, every discrepancy vanishes** at a uniform
membership point with probability at most $m/q$: an endpoint's discrepancy does not depend on
the point, and a failed membership leaves a nonzero multilinear `Advice` or `Imm` discrepancy. -/
theorem RegisterView.prob_claimError_eq_zero_le
    (hfalse : ¬ (view.EndpointsHold values data ∧ view.MembershipHolds data)) :
    Pr{let p ← $ᵗ (Fin view.logRecords → F128)}[view.claimError data values p = 0] ≤
      (view.logRecords : ℝ≥0∞) / Fintype.card F128 := by
  by_cases ha : view.adviceError data = 0
  · by_cases hi : view.immediateError data = 0
    · refine (prEvent_mono _ _ (fun _ => False) ?_).trans (by simp)
      intro p hzero
      refine hfalse ⟨fun e => ?_, (view.membershipHolds_iff_errors_eq_zero data).mpr ⟨ha, hi⟩⟩
      apply sub_eq_zero.mp
      rw [← view.claimError_endpoint data values p e, hzero]
      rfl
    · refine (prEvent_mono _ _ _ ?_).trans (prob_multilinearAt_eq_zero_le _ hi)
      intro p hzero
      rw [← view.claimError_immediate data values p, hzero]
      rfl
  · refine (prEvent_mono _ _ _ ?_).trans (prob_multilinearAt_eq_zero_le _ ha)
    intro p hzero
    rw [← view.claimError_advice data values p, hzero]
    rfl

/-- **A gather's discrepancy** is the coefficients' combination of the discrepancies of its
source's claims.
`crates/binary-jolt-verifier/src/bitz/bridge/verify.rs:69-90` (`combine_gathers`) -/
theorem RegisterView.gatherValue_sub_virtualClaim
    (coefficients : Fin (view.endpointCount + 2) → F128) (source : Fin view.sourceCount) :
    gatherValue view.registration view.live point coefficients values source -
      virtualClaim (gatherWeight view.registration view.live point coefficients source)
        (view.virtualSource source data) =
    coefficients ⬝ᵥ (fun claim => if registeredSource view.registration claim = source then
      view.claimError data values point claim else 0) := by
  unfold gatherValue virtualClaim gatherWeight dotProduct
  simp only [Finset.sum_mul]
  conv_lhs =>
    rhs
    arg 2
    ext i
    rw [Finset.sum_comm]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun claim _ => ?_
  by_cases h : registeredSource view.registration claim = source
  · simp [claimError, h, virtualClaim, mul_sub, Finset.mul_sum, mul_assoc]
  · simp [h]

end BinaryJoltQed.Piop.Stages.M

namespace BinaryJoltQed.Piop.Integer.Bridge

open Verifier.Transcript (F128)
open Interactive
open Hosted (cubeSum)

variable {O : OracleBundle} (view : BridgeView O)

/-- **A padded record slot carries no endpoint weight**: it lies outside every record tile.
`crates/binary-jolt-verifier/src/bitz/bridge/weights.rs::Omega::on_tiles` -/
theorem endpointWeight_onLive (e : Fin view.registration.endpointCount) :
    WeightsOnLive view.live (view.registration.endpointWeight e) := by
  intro i b hpad
  have absent : view.registration.placement.recordAt i = none := by
    unfold RecordPlacement.recordAt
    rw [List.find?_eq_none.mpr]
    · rfl
    intro tile ht
    simp only [decide_eq_true_eq]
    intro hi
    exact (not_lt.mpr hpad) (view.live_eq.symm ▸
      (view.registration.placement.packed i).mpr ⟨tile, ht, hi⟩)
  simp [Registration.endpointWeight, absent]

/-- **Every gather weight vanishes off the live records**: it combines the endpoint weights and
the membership weights, which all do.
`crates/binary-jolt-verifier/src/bitz/bridge/classes.rs::membership_weights` -/
theorem gatherWeight_onLive (point : Fin view.logRecords → F128)
    (coefficients : Fin (view.registration.endpointCount + 2) → F128)
    (source : Fin view.sourceCount) :
    WeightsOnLive view.live
      (gatherWeight view.registration view.live point coefficients source) := by
  intro record bit hPad
  refine Finset.sum_eq_zero fun claim _ => ?_
  have hZero : registeredWeight view.registration view.live point claim record bit = 0 := by
    refine Fin.addCases (fun e => ?_) (fun e => ?_) claim
    · simp only [registeredWeight, Fin.append_left, endpointWeight_onLive view e record bit hPad]
    · fin_cases e <;> simp [registeredWeight, adviceMembershipWeight, immMembershipWeight,
        not_lt.mpr hPad]
  simp [hZero]

/-- **A prefix gather polynomial has degree at most two in each word bit**: it sums products of
two multilinear extensions.
`crates/binary-jolt-verifier/src/bitz/bridge/slots.rs::GATHER_DEGREES` -/
theorem prefixGatherSummand_degreeOf_le
    (weights : Fin view.sourceCount → Fin (2 ^ view.logRecords) → Fin (2 ^ wordBits) → F128)
    (source : Fin view.sourceCount) (data : O.Data) (coordinate : Fin wordBits) :
    (prefixGatherSummand view weights source data).degreeOf coordinate ≤ 2 := by
  unfold prefixGatherSummand
  refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun cycle _ => ?_)
  exact (MvPolynomial.degreeOf_mul_le _ _ _).trans
    (Nat.add_le_add (degreeOf_tableExtension _ _) (degreeOf_tableExtension _ _))

/-- **The prefix gather polynomial sums to the gather's weighted claim**: over the word-bit cube,
$\sum_{b, t} W_j(b, t) \, S_j(b, t) = \sum_{i, b} \Omega_j(i, b) \, V_j(i, b)$, since each
virtual source is the pointer-weighted sum of the native source over the cycles
(`BridgeView.virtualSource`), and the weight vanishes off the live records. On data whose pointer
digits select one cycle, that sum is the native source at that cycle. -/
theorem cubeSum_prefixGatherSummand
    (weights : Fin view.sourceCount → Fin (2 ^ view.logRecords) → Fin (2 ^ wordBits) → F128)
    (source : Fin view.sourceCount) (data : O.Data)
    (hLive : WeightsOnLive view.live (weights source)) :
    cubeSum (prefixGatherSummand view weights source data) =
      virtualClaim (weights source) (view.virtualSource source data) := by
  have hVirtual : VirtualAgreesWithTrace view data := fun _ _ _ _ => rfl
  rw [cubeSum_eq_sum, virtualClaim, Finset.sum_comm (f := fun record bit =>
    weights source record bit * view.virtualSource source data record bit)]
  refine Finset.sum_congr rfl fun bit _ => ?_
  simp only [prefixGatherSummand, map_sum, map_mul, eval_tableExtension_vertex,
    pushedWeightTable, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun record _ => ?_
  by_cases h : record.val < view.live
  · simp only [h, ite_true, hVirtual source record bit h, Finset.mul_sum, mul_assoc]
  · simp only [h, ite_false, hLive record bit (le_of_not_gt h), zero_mul, Finset.sum_const_zero]

/-- **The pointer identities of the M certificate** on `data`: at every cycle point the direct
digit products of the live records extend their pointer indicators; one-hot digits with zero
padding make the certificate identities hold at every cycle point; and the coverage identity at
every cycle gives it at every cycle point with the live digit products.
`crates/binary-jolt-verifier/src/bitz/bridge/certificate.rs:37` (`PointerRelation::new`) and
`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs::check_coverage` (lines 262-280) -/
def PointerIdentities (certificate : PointerCertificateView view) (data : O.Data) : Prop :=
  (∀ point, DigitsMatchPointer certificate data point) ∧
    (view.pointer.OneHot view.live data → ∀ point, PointerCertified certificate data point) ∧
    ((∀ cycle, liveCountTable view data cycle + view.otherCountTable data cycle =
        view.adviceTable data cycle) →
      ∀ point, (∑ record : Fin (2 ^ view.logRecords),
        if record.val < view.live then digitProduct certificate data point record else 0) +
          multilinearAt point (view.otherCountTable data) =
        multilinearAt point (view.adviceTable data))

/-- **A pushed weight at the cycle point is its record sum** over the digit products, when the
direct digit products extend the pointer indicators and the weight vanishes off the live
records: summing over the records first separates each bit weight from its cycle indicator. -/
theorem multilinearAt_pushedWeightTable (certificate : PointerCertificateView view)
    (data : O.Data) (weight : Fin (2 ^ view.logRecords) → Fin (2 ^ wordBits) → F128)
    (bits : Fin wordBits → F128) (cycles : Fin view.logT → F128)
    (hDigits : DigitsMatchPointer certificate data cycles)
    (hLive : WeightsOnLive view.live weight) :
    multilinearAt cycles (atBitPoint bits (pushedWeightTable view weight data)) =
      ∑ i : Fin (2 ^ view.logRecords),
        weightAtBit weight bits i * digitProduct certificate data cycles i := by
  have hBit (t : Fin (2 ^ view.logT)) :
      atBitPoint bits (pushedWeightTable view weight data) t =
        ∑ i, weightAtBit weight bits i * view.pointerIndicator data i t := by
    simp only [atBitPoint, pushedWeightTable, Finset.mul_sum, weightAtBit, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
    by_cases h : i.val < view.live
    · rw [ite_eq_left h, mul_assoc]
    · simp [h, hLive i b (le_of_not_gt h)]
  simp only [multilinearAt, hBit, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i.val < view.live
  · rw [hDigits i h, multilinearAt, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  · simp [weightAtBit, fun b => hLive i b (le_of_not_gt h)]

/-- **The trace facts give a true record preparation input**, given the pointer identities:
each pushed weight is its record sum over the digit products, the coverage identity holds at
$r_3$ with the live digit products, and the pointer certificate holds. -/
theorem record_input_of_identities (certificate : PointerCertificateView view)
    (gatherWeights : Fin view.sourceCount → Fin (2 ^ view.logRecords) → Fin (2 ^ wordBits) → F128)
    (bitPoint : Fin wordBits → F128) (cyclePoint : Fin view.logT → F128) {readCount : ℕ}
    (reads : Fin readCount → BridgeRead)
    (identities : ∀ data, PointerIdentities view certificate data) :
    recordTraceLanguage view gatherWeights bitPoint cyclePoint reads ⊆
      recordPreparationInputLanguage view certificate gatherWeights bitPoint cyclePoint reads := by
  rintro ⟨input, data⟩ ⟨hPushed, hReads, hAdvice, hOther, hParity, hHot, hLive⟩
  obtain ⟨hDigits, hCertified, hCoverage⟩ := identities data
  refine ⟨fun source => (hPushed source).trans (multilinearAt_pushedWeightTable view certificate
    data _ bitPoint cyclePoint (hDigits cyclePoint) (hLive source)), ?_, hReads,
    hCertified hHot cyclePoint⟩
  rw [hOther, hAdvice]
  exact hCoverage hParity cyclePoint

end BinaryJoltQed.Piop.Integer.Bridge
