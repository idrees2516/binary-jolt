import BinaryJoltQed.Piop.Binary.Proofs.Pointer
import BinaryJoltQed.Piop.Binary.Proofs.RecordMember
import BinaryJoltQed.Piop.Integer.Bridge.Proofs.Discrepancy
import ArkLib.Interactive.Choreo.Completeness
import ArkLib.Interactive.Choreo.Knowledge
import VCVio.OracleComp.Constructions.SampleableType.SchwartzZippel

/-!
# Completeness and soundness of the binary record reduction

This file proves three facts about the draw of `RecordReduction`.

* Encoded digits turn the trace language into the input language (`inputLanguage_of_trace`).
* From a true input the member's input claim is its cube sum for every draw (`reduce_complete`).
* A false input survives the draw with probability at most $(m + 1)/q$
  (`reduce_round_by_round_sound`). The discrepancy is a nonzero polynomial in the draw
  (`discrepancy_polynomial`).
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary.RecordReduction

open scoped ENNReal
open Interactive Interaction OracleComp Verifier.Transcript Piop.Hosted MvPolynomial
open Integer (cubeWeight multilinearAt)
open Integer.Bridge (wordBits bitVertex eval_tableExtension eval_tableExtension_vertex
  eval_cubeWeightPolynomial cubeWeightPolynomial)
open Integer.Bridge.DiscrepancyProofs (linear linear_le weight_le)

variable {O : OracleBundle} (R : RecordReduction O) (data : O.Data)
  (bitPoint : Fin wordBits → F128) (cyclePoint writePoint : Fin R.logT → F128)

/-! ## The certificate is linear in the mirror draws -/

/-- A read of the draw vector is linear in the draws. -/
theorem drawAt_linear {n : ℕ} (draws : Fin n → F128) (position : ℕ) :
    DigitLayout.drawAt draws position =
      ∑ j, draws j * DigitLayout.drawAt (Pi.single j 1) position := by
  unfold DigitLayout.drawAt
  split_ifs with h
  · simp [Pi.single_apply]
  · simp

/-- A weighted sum of linear reads is linear in the draws. -/
private theorem sum_linear {κ : Type} [Fintype κ] {n : ℕ} (f : (Fin n → F128) → κ → F128)
    (hf : ∀ draws k, f draws k = ∑ j, draws j * f (Pi.single j 1) k) (a : κ → F128)
    (draws : Fin n → F128) :
    ∑ k, f draws k * a k = ∑ j, draws j * ∑ k, f (Pi.single j 1) k * a k := by
  simp only [hf draws, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- The certificate coefficient of mirror draw $j$: the residual at the $j$-th unit draw. -/
def certificateCoefficient (point : Fin R.logT → F128) (live : F128) (record : ℕ)
    (j : Fin R.pointer.layout.mirrorDrawCount) : F128 :=
  R.pointer.residual data point (R.pointer.layout.mirrorOf (Pi.single j 1))
    (R.pointer.layout.paddingOf (Pi.single j 1)) live record

/-- **The certificate residual is linear in the mirror draws.** -/
theorem residual_linear (point : Fin R.logT → F128) (live : F128) (record : ℕ)
    (mirrorDraws : Fin R.pointer.layout.mirrorDrawCount → F128) :
    R.pointer.residual data point (R.pointer.layout.mirrorOf mirrorDraws)
        (R.pointer.layout.paddingOf mirrorDraws) live record =
      ∑ j, mirrorDraws j * R.certificateCoefficient data point live record j := by
  let target (position : Fin R.pointer.layout.mirrored.length) : F128 :=
    Protocol.mirrorTarget
        (R.pointer.layout.chunkPoint point (R.pointer.layout.mirrored.get position)) +
      R.pointer.directRead data point (R.pointer.layout.mirrored.get position) record *
        R.pointer.mirroredRead data point (R.pointer.layout.mirrored.get position) record
  let total (digit : Fin R.pointer.layout.digitCount) : F128 :=
    (1 + live) * (1 + R.pointer.stored data record digit ⟨0, Nat.two_pow_pos _⟩)
  have hSplit (draws : Fin R.pointer.layout.mirrorDrawCount → F128) :
      R.pointer.residual data point (R.pointer.layout.mirrorOf draws)
          (R.pointer.layout.paddingOf draws) live record =
        ∑ position, R.pointer.layout.mirrorOf draws (R.pointer.layout.mirrored.get position) *
          target position + ∑ digit, R.pointer.layout.paddingOf draws digit * total digit := by
    simp only [DigitPointer.residual, DigitPointer.paddingRead, Finset.mul_sum, target, total]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
  have hMirror := sum_linear (fun draws position => R.pointer.layout.mirrorOf draws
    (R.pointer.layout.mirrored.get position)) (fun draws _ => drawAt_linear draws _) target
    mirrorDraws
  have hPadding := sum_linear (fun draws digit => R.pointer.layout.paddingOf draws digit)
    (fun draws _ => drawAt_linear draws _) total mirrorDraws
  simp only [certificateCoefficient, hSplit]
  beta_reduce at hMirror hPadding
  rw [hMirror, hPadding, ← Finset.sum_add_distrib]
  simp only [mul_add]

/-! ## The discrepancy polynomial -/

/-- The four blocks of the draw can be set independently. -/
private theorem split_draw (mix : Fin R.sources.length → F128) (count write : F128)
    (point : Fin R.logRecords → F128) (mirror : Fin R.pointer.layout.mirrorDrawCount → F128) :
    ∃ draws : Fin R.drawCount → F128, mixAt draws = mix ∧ countCoefficient draws = count ∧
      writeCoefficient draws = (R.writeCount : F128) * write ∧ recordPoint draws = point ∧
      mirrorDraws draws = mirror := by
  refine ⟨Fin.append mix (Fin.append (fun _ : Fin 1 => count)
    (Fin.append (fun _ : Fin R.writeCount => write) (Fin.append point mirror))), ?_⟩
  simp [funext_iff, mixAt, countCoefficient, writeCoefficient, recordPoint, mirrorDraws]

/-- The interpolated residuals at a record vertex are that record's residual. -/
private theorem multilinearAt_vertex {n : ℕ} (table : Fin (2 ^ n) → F128)
    (record : Fin (2 ^ n)) : multilinearAt (bitVertex record) table = table record := by
  rw [← eval_tableExtension, eval_tableExtension_vertex]

/-- The difference of two inputs, claim by claim. -/
private def inputDifference {k : ℕ} (input honest : RecordInput k) : RecordInput k where
  pushed source := input.pushed source - honest.pushed source
  count := input.count - honest.count
  highIncrement := input.highIncrement - honest.highIncrement

/-- If the mixed claims equal the interpolated residuals for every draw, the input is true. -/
private theorem recover (input : RecordInput R.sources.length)
    (hZero : ∀ draws : Fin R.drawCount → F128,
      R.inputClaim draws (inputDifference input (R.honestInput data bitPoint cyclePoint
        writePoint)) = multilinearAt (recordPoint draws) fun record =>
          R.pointer.residual data cyclePoint (R.pointer.layout.mirrorOf (mirrorDraws draws))
            (R.pointer.layout.paddingOf (mirrorDraws draws)) (R.liveIndicator record) record) :
    (input, data) ∈ R.inputLanguage bitPoint cyclePoint writePoint := by
  let honest := R.honestInput data bitPoint cyclePoint writePoint
  have hAll (mix : Fin R.sources.length → F128) (count write : F128)
      (record : Fin (2 ^ R.logRecords)) (mirror : Fin R.pointer.layout.mirrorDrawCount → F128) :
      ∑ s, mix s * (input.pushed s - honest.pushed s) + count * (input.count - honest.count) +
          (R.writeCount : F128) * write * (input.highIncrement - honest.highIncrement) =
        R.pointer.residual data cyclePoint (R.pointer.layout.mirrorOf mirror)
          (R.pointer.layout.paddingOf mirror) (R.liveIndicator record) record := by
    obtain ⟨draws, hMix, hCount, hWrite, hPoint, hMirror⟩ :=
      R.split_draw mix count write (bitVertex record) mirror
    have h := hZero draws
    rw [hPoint, hMirror, multilinearAt_vertex] at h
    simpa only [inputClaim, inputDifference, hMix, hCount, hWrite] using h
  have hCert : R.pointer.Certified data cyclePoint R.logRecords R.live := fun mirror record => by
    simpa [liveIndicator] using (hAll 0 0 0 record mirror).symm
  let first : Fin (2 ^ R.logRecords) := ⟨0, Nat.two_pow_pos _⟩
  have hFirst : ∀ (mix : Fin R.sources.length → F128) (count write : F128),
      ∑ s, mix s * (input.pushed s - honest.pushed s) + count * (input.count - honest.count) +
      (R.writeCount : F128) * write * (input.highIncrement - honest.highIncrement) = 0 :=
    fun mix count write => (hAll mix count write first 0).trans (by
      simpa [liveIndicator] using hCert 0 first)
  refine ⟨fun s => sub_eq_zero.mp ?_, sub_eq_zero.mp ?_, fun hWrites => sub_eq_zero.mp ?_, hCert⟩
  · simpa [ite_mul, honest, honestInput] using hFirst (fun j => if j = s then 1 else 0) 0 0
  · simpa [honest, honestInput] using hFirst 0 1 0
  · simpa [writeCount, hWrites, honest, honestInput] using hFirst 0 0 1

/-- **A false input leaves a nonzero polynomial in the draw** of total degree at most $m + 1$,
whose value at each draw is the error in the member's input claim. -/
theorem discrepancy_polynomial (input : RecordInput R.sources.length)
    (hFalse : (input, data) ∉ R.inputLanguage bitPoint cyclePoint writePoint) :
    ∃ P : MvPolynomial (Fin R.drawCount) F128, P ≠ 0 ∧ P.totalDegree ≤ R.logRecords + 1 ∧
      ∀ draws, eval draws P = R.inputClaim draws input -
        cubeSum (R.summand bitPoint cyclePoint writePoint draws data) := by
  let difference := inputDifference input (R.honestInput data bitPoint cyclePoint writePoint)
  let k := R.sources.length
  let mixVar : Fin k → Fin R.drawCount := fun s => Fin.castAdd _ s
  let countVar : Fin R.drawCount := Fin.natAdd k (Fin.castAdd _ 0)
  let writeVar : Fin R.writeCount → Fin R.drawCount := fun w =>
    Fin.natAdd k (Fin.natAdd 1 (Fin.castAdd _ w))
  let pointVar : Fin R.logRecords → Fin R.drawCount := fun j =>
    Fin.natAdd k (Fin.natAdd 1 (Fin.natAdd R.writeCount (Fin.castAdd _ j)))
  let mirrorVar : Fin R.pointer.layout.mirrorDrawCount → Fin R.drawCount := fun j =>
    Fin.natAdd k (Fin.natAdd 1 (Fin.natAdd R.writeCount (Fin.natAdd R.logRecords j)))
  let P := linear mixVar difference.pushed + X countVar * C difference.count +
    linear writeVar (fun _ => difference.highIncrement) -
    ∑ record : Fin (2 ^ R.logRecords), rename pointVar (cubeWeightPolynomial R.logRecords record) *
      linear mirrorVar (R.certificateCoefficient data cyclePoint (R.liveIndicator record) record)
  have hEval (draws : Fin R.drawCount → F128) : eval draws P =
      R.inputClaim draws difference - multilinearAt (recordPoint draws) fun record =>
        R.pointer.residual data cyclePoint (R.pointer.layout.mirrorOf (mirrorDraws draws))
          (R.pointer.layout.paddingOf (mirrorDraws draws)) (R.liveIndicator record) record := by
    simp only [multilinearAt, residual_linear]
    simp only [P, linear, map_sub, map_add, map_sum, map_mul, eval_X, eval_C, eval_rename,
      eval_cubeWeightPolynomial, inputClaim, writeCoefficient, Finset.sum_mul]
    rfl
  have hDifference (draws : Fin R.drawCount → F128) : R.inputClaim draws input -
      cubeSum (R.summand bitPoint cyclePoint writePoint draws data) = eval draws P := by
    rw [hEval, cubeSum_summand]
    simp only [inputClaim, difference, inputDifference, mul_sub, Finset.sum_sub_distrib]
    ring
  refine ⟨P, fun hP => hFalse (R.recover data bitPoint cyclePoint writePoint input fun draws =>
    sub_eq_zero.mp ((hEval draws).symm.trans (by rw [hP, map_zero]))), ?_,
    fun draws => (hDifference draws).symm⟩
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans
      (max_le ((linear_le _ _).trans (by omega)) ((totalDegree_mul _ _).trans (by simp))))
      ((linear_le _ _).trans (by omega)))
  · exact totalDegree_finsetSum_le fun record _ => (totalDegree_mul _ _).trans
      (Nat.add_le_add ((totalDegree_rename_le _ _).trans (weight_le _ _)) (linear_le _ _))

/-! ## Completeness and soundness -/

/-- From a true input, the member's input claim is its cube sum for every draw. -/
theorem inputClaim_of_input (input : RecordInput R.sources.length)
    (hInput : (input, data) ∈ R.inputLanguage bitPoint cyclePoint writePoint)
    (draws : Fin R.drawCount → F128) :
    R.inputClaim draws input = cubeSum (R.summand bitPoint cyclePoint writePoint draws data) := by
  obtain ⟨hPushed, hCount, hHigh, hCert⟩ := hInput
  dsimp only at hPushed hCount hHigh hCert
  rw [cubeSum_summand]
  have hResidual : (multilinearAt (recordPoint draws) fun record : Fin (2 ^ R.logRecords) =>
      R.pointer.residual data cyclePoint (R.pointer.layout.mirrorOf (mirrorDraws draws))
        (R.pointer.layout.paddingOf (mirrorDraws draws)) (R.liveIndicator record) record) = 0 := by
    exact Finset.sum_eq_zero fun record _ =>
      mul_eq_zero_of_right _ (hCert (mirrorDraws draws) record)
  rw [hResidual, add_zero]
  have hWrite : writeCoefficient draws * input.highIncrement = writeCoefficient draws *
      (R.honestInput data bitPoint cyclePoint writePoint).highIncrement := by
    cases hWrites : R.writes
    · rw [writeCoefficient_of_not R draws hWrites, zero_mul, zero_mul]
    · rw [hHigh hWrites]
      rfl
  simp only [inputClaim, hWrite]
  simp only [hPushed, hCount]
  rfl

/-- **The records the reduction speaks about are the committed ones**: if the digits encode
cycles inside the trace, zero on dead records, and the claims are the honest cycle-join
outputs, then the input is true. -/
theorem inputLanguage_of_trace (cycle : O.Data → ℕ → ℕ) :
    R.traceLanguage bitPoint cyclePoint writePoint cycle ⊆
      R.inputLanguage bitPoint cyclePoint writePoint := by
  rintro ⟨input, data⟩ ⟨hEncodes, hDead, hPushed, hCount, hHigh⟩
  dsimp only at hEncodes hDead hPushed hCount hHigh
  have hProduct (point : Fin R.logT → F128) (record : Fin (2 ^ R.logRecords)) :=
    R.pointer.digitProduct_of_encodes data R.logRecords (cycle data) hEncodes point record
      record.isLt
  refine ⟨fun source => (hPushed source).trans ?_, hCount.trans ?_, fun hWrites =>
    (hHigh hWrites).trans ?_,
    R.pointer.certified_of_encodes data R.logRecords R.live (cycle data) hEncodes
      hDead cyclePoint⟩
  · simp only [hProduct]
  · have hTail : ∑ record ∈ Finset.Ico R.live (2 ^ R.logRecords),
        R.liveIndicator record * cubeWeight cyclePoint (cycle data record) = 0 :=
      Finset.sum_eq_zero fun record hRecord => by
        simp [liveIndicator, not_lt.mpr (Finset.mem_Ico.mp hRecord).1]
    simp only [hProduct]
    rw [Fin.sum_univ_eq_sum_range (fun record => R.liveIndicator record *
      cubeWeight cyclePoint (cycle data record)), ← Finset.sum_range_add_sum_Ico _ R.live_le,
      hTail, add_zero]
    exact Finset.sum_congr rfl fun record hRecord => by
      rw [liveIndicator, ite_eq_left (Finset.mem_range.mp hRecord), one_mul]
  · simp only [hProduct]

/-- **Completeness of the record draw**, with error zero: from a true input, every draw gives a
true member input claim. -/
theorem reduce_complete
    (oracle : StatefulOracle unifSpec (challengeSpec oracleRoles R.protocolSpec)) :
    (Choreo.oracleReduction R.reduce).completeness oracle
      {pair | pair.1 ∈ R.inputLanguage bitPoint cyclePoint writePoint}
      {pair | pair.1 ∈ R.outputLanguage bitPoint cyclePoint writePoint} 0 := by
  refine Choreo.PerfectlyComplete.completeness ?_ oracle
  rintro ⟨input, data⟩ w hInput obs hobs
  simp only [Choreo.jointRun, reduce, Choreo.withInputOracles] at hobs
  rw [Choreo.jointRunAux_challenge] at hobs
  simp only [Choreo.jointRunAux_finish, simulateQ_pure, support_bind,
    support_pure, Set.mem_iUnion, Set.mem_singleton_iff, exists_prop, exists_eq_left,
    Choreo.VerifierComp.eval_monadPure] at hobs
  obtain ⟨draws, -, rfl⟩ := hobs
  try dsimp only [OracleMap.weaken, Choreo.PrefixOf.map, OracleMap.comp, OracleMap.id,
    Function.comp_apply]
  refine ⟨by simp, ?_⟩
  exact R.inputClaim_of_input data bitPoint cyclePoint writePoint input hInput draws

/-- **Round-by-round soundness of the record draw**, with error $(m + 1)/q$: a false input
leaves a nonzero polynomial of total degree at most $m + 1$ in the draw. -/
theorem reduce_round_by_round_sound :
    (Choreo.oracleVerifier R.reduce).rbrSoundness
      (R.inputLanguage bitPoint cyclePoint writePoint)
      (R.outputLanguage bitPoint cyclePoint writePoint) R.rbrError := by
  refine RBRSoundnessTree.oracleVerifier_rbrSoundnessUsing _ _ _ _ _
    fun ⟨input, data⟩ hFalse => ?_
  have hExists := R.discrepancy_polynomial data bitPoint cyclePoint writePoint input hFalse
  have hSpec := Classical.choose_spec hExists
  refine .oracleChallenge (fun draws => eval draws (Classical.choose hExists) = 0) (fun _ => ?_)
    fun draws => .done fun hBad hAccept => hBad ?_
  · exact prEvent_eval_eq_zero_univ_le_div _ hSpec.1 hSpec.2.1
  · erw [Choreo.oracleVerifier_validAcceptance_iff] at hAccept
    exact (hSpec.2.2 draws).trans (sub_eq_zero.mpr hAccept.2)

end BinaryJoltQed.Piop.Binary.RecordReduction
