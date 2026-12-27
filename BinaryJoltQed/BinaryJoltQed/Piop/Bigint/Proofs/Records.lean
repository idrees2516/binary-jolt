import BinaryJoltQed.Piop.Bigint.Defs.Records
import BinaryJoltQed.Piop.Integer.Bridge.Proofs.Cube
import BinaryJoltQed.Piop.Integer.Bridge.Statements

/-!
# The claims of an Xbigint record reduction hold exactly on the honest reads

The verifier turns each opened value into a linear claim on the stored pointer indicators. The
digit claims hold exactly when each opened digit is its direct read's extension. Given those,
the combined claim holds exactly when the combined value is the folded residual plus the mirror
constant. The mirror constant appears twice and cancels in characteristic two.

## Main statements

* `RecordReduction.multilinearAt_readTable`: a read's extension is its constant plus the
  extension of its linear read.
* `RecordReduction.multilinearAt_combinedWeight`: the combined claim's read splits into the
  padding and mirror reads.
* `RecordReduction.readClaimsHold_iff`: the verifier's claims hold exactly when the opened
  values are the honest ones.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Bigint.RecordReduction

open Interactive Verifier.Transcript
open Integer (cubeWeight multilinearAt)

variable {O : OracleBundle} (R : RecordReduction O)

/-- **A read's extension is its constant plus the extension of its linear read**, since the
equality weights of the record cube sum to one. -/
theorem multilinearAt_readTable (data : O.Data) (cycle : Fin R.logT → F128)
    (draws : Fin R.mirrorCount → F128) (read : Fin R.certificateReadCount)
    (point : Fin R.logRecords → F128) :
    multilinearAt point (R.readTable data cycle draws read) =
      R.readConstant cycle draws read +
        multilinearAt point (R.linearRead data (R.readWeight cycle draws read)) := by
  have hOne := Integer.Bridge.sum_cubeWeight point
  unfold multilinearAt
  simp only [readTable_eq]
  rw [Finset.sum_congr rfl fun (index : Fin (2 ^ R.logRecords)) _ => mul_add (cubeWeight point (index : ℕ))
      (R.readConstant cycle draws read) (R.linearRead data (R.readWeight cycle draws read) index),
    Finset.sum_add_distrib, ← Finset.sum_mul, hOne, one_mul]

/-- **The extension is linear in the table.** -/
private theorem multilinearAt_linear {ι : Type} (s : Finset ι) (point : Fin R.logRecords → F128)
    (a : F128) (f : Fin (2 ^ R.logRecords) → F128) (b : ι → F128)
    (g : ι → Fin (2 ^ R.logRecords) → F128) :
    multilinearAt point (fun record => a * f record + ∑ i ∈ s, b i * g i record) =
      a * multilinearAt point f + ∑ i ∈ s, b i * multilinearAt point (g i) := by
  unfold multilinearAt
  have hTerm : ∀ record : Fin (2 ^ R.logRecords),
      cubeWeight point (record : ℕ) * (a * f record + ∑ i ∈ s, b i * g i record) =
        a * (cubeWeight point (record : ℕ) * f record) +
          ∑ i ∈ s, b i * (cubeWeight point (record : ℕ) * g i record) := by
    intro record
    rw [mul_add, Finset.mul_sum]
    exact congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun _ _ => by ring)
  rw [Finset.sum_congr rfl fun record _ => hTerm record, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_comm]
  exact congrArg
    (fun t => a * (∑ record : Fin (2 ^ R.logRecords), cubeWeight point (record : ℕ) * f record) + t)
    (Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm)

/-- A linear read is additive in its weights. -/
private theorem linearRead_add (data : O.Data)
    (w w' : ∀ index : Fin R.digitCount, Fin (2 ^ R.pointer.width index - 1) → F128)
    (record : Fin (2 ^ R.logRecords)) :
    R.linearRead data (fun index entry => w index entry + w' index entry) record =
      R.linearRead data w record + R.linearRead data w' record := by
  unfold linearRead
  exact (Finset.sum_congr rfl fun _ _ =>
    (Finset.sum_congr rfl fun _ _ => add_mul ..).trans Finset.sum_add_distrib).trans
      Finset.sum_add_distrib

/-- A linear read commutes with scaling its weights. -/
private theorem linearRead_mul (data : O.Data) (a : F128)
    (w : ∀ index : Fin R.digitCount, Fin (2 ^ R.pointer.width index - 1) → F128)
    (record : Fin (2 ^ R.logRecords)) :
    R.linearRead data (fun index entry => a * w index entry) record =
      a * R.linearRead data w record := by
  unfold linearRead
  exact (Finset.sum_congr rfl fun _ _ =>
    (Finset.sum_congr rfl fun _ _ => mul_assoc ..).trans (Finset.mul_sum ..).symm).trans
      (Finset.mul_sum ..).symm

/-- A linear read commutes with summing its weights. -/
private theorem linearRead_sum {ι : Type} (s : Finset ι) (data : O.Data)
    (v : ι → ∀ index : Fin R.digitCount, Fin (2 ^ R.pointer.width index - 1) → F128)
    (record : Fin (2 ^ R.logRecords)) :
    R.linearRead data (fun index entry => ∑ i ∈ s, v i index entry) record =
      ∑ i ∈ s, R.linearRead data (v i) record := by
  unfold linearRead
  exact (Finset.sum_congr rfl fun _ _ =>
    (Finset.sum_congr rfl fun _ _ => Finset.sum_mul ..).trans Finset.sum_comm).trans
      Finset.sum_comm

/-- A linear read of a linear combination of weights is that combination of linear reads. -/
private theorem linearRead_combination {ι : Type} (s : Finset ι) (data : O.Data) (a : F128)
    (w : ∀ index : Fin R.digitCount, Fin (2 ^ R.pointer.width index - 1) → F128) (b : ι → F128)
    (v : ι → ∀ index : Fin R.digitCount, Fin (2 ^ R.pointer.width index - 1) → F128)
    (record : Fin (2 ^ R.logRecords)) :
    R.linearRead data (fun index entry => a * w index entry + ∑ i ∈ s, b i * v i index entry)
        record =
      a * R.linearRead data w record + ∑ i ∈ s, b i * R.linearRead data (v i) record := by
  rw [R.linearRead_add data (fun index entry => a * w index entry)
      (fun index entry => ∑ i ∈ s, b i * v i index entry),
    R.linearRead_mul data a w,
    R.linearRead_sum s data (fun i index entry => b i * v i index entry)]
  exact congrArg (a * R.linearRead data w record + ·)
    (Finset.sum_congr rfl fun i _ => R.linearRead_mul data (b i) (v i) record)

/-- **The combined claim's read splits** into the dead mass times the padding read and, for each
mirrored digit, $\beta_u D_u$ times its mirror read. -/
theorem multilinearAt_combinedWeight (data : O.Data) (cycle : Fin R.logT → F128)
    (draws : Fin R.mirrorCount → F128) (point : Fin R.logRecords → F128)
    (values : Fin R.outputCount → F128) :
    multilinearAt point (R.linearRead data (R.combinedWeight cycle draws point values)) =
      R.deadMass point *
          multilinearAt point (R.linearRead data (R.readWeight cycle draws R.padding)) +
        ∑ mirror : Fin R.mirrored.length,
          R.coefficient draws (R.mirrored.get mirror) false *
            R.openedDigit values (R.mirrored.get mirror) *
              multilinearAt point
                (R.linearRead data (R.readWeight cycle draws (R.reflected mirror))) := by
  have hRead : R.linearRead data (R.combinedWeight cycle draws point values) =
      fun record => R.deadMass point *
          R.linearRead data (R.readWeight cycle draws R.padding) record +
        ∑ mirror : Fin R.mirrored.length,
          R.coefficient draws (R.mirrored.get mirror) false *
            R.openedDigit values (R.mirrored.get mirror) *
              R.linearRead data (R.readWeight cycle draws (R.reflected mirror)) record := by
    funext record
    exact R.linearRead_combination Finset.univ data (R.deadMass point)
      (R.readWeight cycle draws R.padding)
      (fun mirror => R.coefficient draws (R.mirrored.get mirror) false *
        R.openedDigit values (R.mirrored.get mirror))
      (fun mirror => R.readWeight cycle draws (R.reflected mirror)) record
  rw [hRead, multilinearAt_linear]

/-- The digit claim holds exactly when the opened digit is honest. -/
theorem digitClaim_iff (data : O.Data) (cycle : Fin R.logT → F128)
    (draws : Fin R.mirrorCount → F128) (point : Fin R.logRecords → F128)
    (values : Fin R.outputCount → F128) (index : Fin R.digitCount) :
    R.TensorClaimHolds data point (R.readWeight cycle draws (R.digit index))
        (R.digitClaimValue cycle draws values index) ↔
      R.openedDigit values index = R.honestDigit data cycle draws point index := by
  rw [TensorClaimHolds, digitClaimValue, honestDigit, multilinearAt_readTable]
  have h2 : (2 : F128) = 0 := CharTwo.two_eq_zero
  constructor <;> intro h <;>
    linear_combination (-1 : F128) * h - R.readConstant cycle draws (R.digit index) * h2

/-- The residual folded at the honest reads, written with the opened digits and the linear
reads of the padding and mirror reads. -/
theorem honestCombined_eq (data : O.Data) (cycle : Fin R.logT → F128)
    (draws : Fin R.mirrorCount → F128) (point : Fin R.logRecords → F128)
    (values : Fin R.outputCount → F128)
    (hDigits : ∀ index, R.openedDigit values index = R.honestDigit data cycle draws point index) :
    R.honestCombined data cycle draws point =
      R.deadMass point * (R.readConstant cycle draws R.padding +
          multilinearAt point (R.linearRead data (R.readWeight cycle draws R.padding))) +
        ∑ mirror : Fin R.mirrored.length,
          R.coefficient draws (R.mirrored.get mirror) false *
            R.openedDigit values (R.mirrored.get mirror) *
              (R.readConstant cycle draws (R.reflected mirror) + multilinearAt point
                (R.linearRead data (R.readWeight cycle draws (R.reflected mirror)))) := by
  simp only [honestDigit] at hDigits
  have h2 : (2 : F128) = 0 := CharTwo.two_eq_zero
  simp only [honestCombined, foldedResidual, residual_eq, mirrorConstant_eq, deadMass, map_add,
    map_mul, map_sum, map_one, MvPolynomial.eval_X, MvPolynomial.eval_C, Option.elim_some, Option.elim_none,
    ← hDigits, ← multilinearAt_readTable]
  simp only [mul_add, Finset.sum_add_distrib, mul_assoc]
  linear_combination
    (∑ mirror : Fin R.mirrored.length, R.coefficient draws (R.mirrored.get mirror) false *
      Protocol.mirrorTarget (R.chunkPoint cycle (R.mirrored.get mirror))) * h2

/-- **The verifier's claims hold exactly when the opened values are the honest ones.**

How to read it: `ReadClaimsHold` is what the verifier checks on the stored indicators.
`ReadsHold` says each opened digit is its direct read's extension at $\rho$, and the combined
value is the folded residual plus the mirror constant.

Why no premise: the reads are affine in the stored indicators. The equality weights sum to one,
so each constant passes through the extension. The mirror constant cancels in characteristic
two.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record/terminal.rs::bigint_claims_with`,
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record/terminal.rs::bigint_outputs` -/
theorem readClaimsHold_iff (data : O.Data) (cycle : Fin R.logT → F128)
    (draws : Fin R.mirrorCount → F128) (point : Fin R.logRecords → F128)
    (values : Fin R.outputCount → F128) :
    R.ReadClaimsHold data cycle draws point values ↔
      R.ReadsHold data cycle draws point values := by
  have h2 : (2 : F128) = 0 := CharTwo.two_eq_zero
  simp only [ReadClaimsHold, ReadsHold, digitClaim_iff]
  refine and_congr_right fun hDigits => ?_
  rw [honestCombined_eq R data cycle draws point values hDigits, TensorClaimHolds,
    multilinearAt_combinedWeight, combinedClaimValue]
  simp only [mul_add, Finset.sum_add_distrib]
  constructor
  · intro h
    linear_combination (-1 : F128) * h - (R.deadMass point * R.readConstant cycle draws R.padding +
      ∑ mirror : Fin R.mirrored.length, R.coefficient draws (R.mirrored.get mirror) false *
        R.openedDigit values (R.mirrored.get mirror) *
          R.readConstant cycle draws (R.reflected mirror)) * h2
  · intro h
    linear_combination (-1 : F128) * h - (R.deadMass point * R.readConstant cycle draws R.padding +
      ∑ mirror : Fin R.mirrored.length, R.coefficient draws (R.mirrored.get mirror) false *
        R.openedDigit values (R.mirrored.get mirror) *
          R.readConstant cycle draws (R.reflected mirror)) * h2

end BinaryJoltQed.Piop.Bigint.RecordReduction
