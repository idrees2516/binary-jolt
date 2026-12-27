import BinaryJoltQed.Piop.Bigint.Defs.Records

/-!
# The Xbigint record phase vector, split into each class's draws

Rust's `RegisteredBigint::prepare` draws the whole `BigintRecord` phase as one vector. First come
the $2n$ coefficients of the pushed weights, for $n$ classes: class $j$ reads the `Advice` push
with coefficient $j$ and the `Imm` push with coefficient $n + j$
(`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs:460-465`,
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs:477`). Then each class, in class order,
draws its coverage coefficient $\beta$
(`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs:493`), its certificate point $\tau$ and
its mirror coefficients
(`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record.rs::BigintRecordReduction::prepare`).

This file names that split, as `splitGammas` does for the registration's coefficients.

## Main definitions

* `RecordReduction.classCoordinates`, `recordCoordinates`: the lengths of a class's block and of
  the whole vector.
* `splitRecordVector`: the vector as the pushed coefficients and one block per class.
* `ClassDraws.ofCoordinates`, `recordDraws`: each class's `ClassDraws`.

## Main statements

* `recordDraws_advice`, `recordDraws_imm`, `recordDraws_coverage`: the coordinates that class
  $j$'s three input coefficients read.
* `adviceIndex_ne_immIndex`, `adviceIndex_ne_coverageIndex`, `immIndex_ne_coverageIndex`: these
  are three different coordinates.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Bigint

open Interactive Verifier.Transcript

variable {O : OracleBundle} {n : ℕ}

/-- **The length of one class's block** in the record phase: $\beta$, the $m$ coordinates of
$\tau$, then the mirror coefficients.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::prepare`,
`binary-jolt-verifier/src/bitz/bridge/bigint_record.rs::BigintRecordReduction::prepare` -/
abbrev RecordReduction.classCoordinates (R : RecordReduction O) : ℕ :=
  1 + R.logRecords + R.mirrorCount

/-- **The length of the record phase vector**: two pushed coefficients per class, then each
class's block. -/
abbrev recordCoordinates (classes : Fin n → RecordReduction O) : ℕ :=
  2 * n + ∑ j, (classes j).classCoordinates

/-- **The record phase vector in Rust's order**: the $2n$ pushed coefficients, read as
coefficient $s$ of class $j$ at position $j + n s$, then each class's block in class order.

How to read it: `finProdFinEquiv` puts $(s, j)$ at $j + n s$, so $s = 0$ is the `Advice` push and
$s = 1$ the `Imm` push. `finSigmaFinEquiv` puts class $j$'s block after the blocks before it.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::prepare` -/
def splitRecordVector (classes : Fin n → RecordReduction O) :
    (Fin (recordCoordinates classes) → F128) ≃
      (Fin 2 → Fin n → F128) × ((j : Fin n) → Fin (classes j).classCoordinates → F128) :=
  (Fin.appendEquiv (2 * n) _).symm.trans
    (Equiv.prodCongr
      ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl F128)).trans (Equiv.curry _ _ _))
      ((Equiv.arrowCongr finSigmaFinEquiv.symm (Equiv.refl F128)).trans
        (Equiv.piCurry fun _ _ => F128)))

/-- **One class's draws** from its two pushed coefficients and its block: $\beta$ first, then
$\tau$, then the mirror coefficients.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::prepare`,
`binary-jolt-verifier/src/bitz/bridge/bigint_record.rs::BigintRecordReduction::prepare` -/
def ClassDraws.ofCoordinates {R : RecordReduction O} (advice imm : F128)
    (block : Fin R.classCoordinates → F128) : ClassDraws R where
  advice := advice
  imm := imm
  coverage := block (Fin.castAdd R.mirrorCount (Fin.castAdd R.logRecords 0))
  tau i := block (Fin.castAdd R.mirrorCount (Fin.natAdd 1 i))
  mirror i := block (Fin.natAdd (1 + R.logRecords) i)

/-- **Class $j$'s draws inside the record phase vector.**
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::prepare` -/
def recordDraws (classes : Fin n → RecordReduction O) (v : Fin (recordCoordinates classes) → F128)
    (j : Fin n) : ClassDraws (classes j) :=
  ClassDraws.ofCoordinates ((splitRecordVector classes v).1 0 j)
    ((splitRecordVector classes v).1 1 j) ((splitRecordVector classes v).2 j)

/-- The coordinate of class $j$'s `Advice` coefficient: $j$. -/
def adviceIndex (classes : Fin n → RecordReduction O) (j : Fin n) :
    Fin (recordCoordinates classes) :=
  Fin.castAdd _ (finProdFinEquiv (0, j))

/-- The coordinate of class $j$'s `Imm` coefficient: $n + j$. -/
def immIndex (classes : Fin n → RecordReduction O) (j : Fin n) :
    Fin (recordCoordinates classes) :=
  Fin.castAdd _ (finProdFinEquiv (1, j))

/-- The coordinate of class $j$'s coverage coefficient $\beta$: the first of its block. -/
def coverageIndex (classes : Fin n → RecordReduction O) (j : Fin n) :
    Fin (recordCoordinates classes) :=
  Fin.natAdd (2 * n) (finSigmaFinEquiv
    ⟨j, Fin.castAdd (classes j).mirrorCount (Fin.castAdd (classes j).logRecords 0)⟩)

variable (classes : Fin n → RecordReduction O) (v : Fin (recordCoordinates classes) → F128)
  (j : Fin n)

/-- Class $j$'s `Advice` coefficient is coordinate `adviceIndex`. -/
theorem recordDraws_advice : (recordDraws classes v j).advice = v (adviceIndex classes j) := rfl

/-- Class $j$'s `Imm` coefficient is coordinate `immIndex`. -/
theorem recordDraws_imm : (recordDraws classes v j).imm = v (immIndex classes j) := rfl

/-- Class $j$'s coverage coefficient is coordinate `coverageIndex`. -/
theorem recordDraws_coverage :
    (recordDraws classes v j).coverage = v (coverageIndex classes j) := rfl

/-- Coordinate $i$ of class $j$'s point $\tau$ follows its $\beta$. -/
theorem recordDraws_tau (i : Fin (classes j).logRecords) :
    (recordDraws classes v j).tau i = v (Fin.natAdd (2 * n) (finSigmaFinEquiv
      ⟨j, Fin.castAdd (classes j).mirrorCount (Fin.natAdd 1 i)⟩)) := rfl

/-- Mirror coefficient $i$ of class $j$ follows its point. -/
theorem recordDraws_mirror (i : Fin (classes j).mirrorCount) :
    (recordDraws classes v j).mirror i = v (Fin.natAdd (2 * n) (finSigmaFinEquiv
      ⟨j, Fin.natAdd (1 + (classes j).logRecords) i⟩)) := rfl

/-- The `Advice` coefficient of class $j$ sits at $j$. -/
theorem adviceIndex_val : (adviceIndex classes j).val = j.val := by
  simp [adviceIndex, finProdFinEquiv_apply_val]

/-- The `Imm` coefficient of class $j$ sits at $n + j$. -/
theorem immIndex_val : (immIndex classes j).val = n + j.val := by
  simp [immIndex, finProdFinEquiv_apply_val, Nat.add_comm]

/-- Every class's $\beta$ comes after the $2n$ pushed coefficients. -/
theorem le_coverageIndex_val : 2 * n ≤ (coverageIndex classes j).val := by
  simp [coverageIndex]

/-- The `Advice` and `Imm` coefficients of a class are different coordinates. -/
theorem adviceIndex_ne_immIndex : adviceIndex classes j ≠ immIndex classes j := fun h => by
  have := congrArg Fin.val h
  rw [adviceIndex_val, immIndex_val] at this
  have := j.isLt
  omega

/-- The `Advice` coefficient and $\beta$ of a class are different coordinates. -/
theorem adviceIndex_ne_coverageIndex : adviceIndex classes j ≠ coverageIndex classes j :=
  fun h => by
    have h' := congrArg Fin.val h
    have := le_coverageIndex_val classes j
    rw [adviceIndex_val] at h'
    have := j.isLt
    omega

/-- The `Imm` coefficient and $\beta$ of a class are different coordinates. -/
theorem immIndex_ne_coverageIndex : immIndex classes j ≠ coverageIndex classes j := fun h => by
  have h' := congrArg Fin.val h
  have := le_coverageIndex_val classes j
  rw [immIndex_val] at h'
  have := j.isLt
  omega

end BinaryJoltQed.Piop.Bigint
