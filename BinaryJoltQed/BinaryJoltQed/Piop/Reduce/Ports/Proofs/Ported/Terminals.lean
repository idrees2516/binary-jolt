import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.FromDescriptor

/-!
# The terminals of a ported family's members agree with their summands

A member's terminal computes its summand at the member's point from values that the prover
reported. This file proves that the terminal equals the summand there, when each reported value
is the value of its column at the point.

## Main statements

* `formulaMember_terminal`: the terminal of a formula member is its summand at the point.
* `PortedDescriptor.incrementMember_terminal`: the same for the increment summand of $\mu'$,
  which reads the same endpoint as the write member.
* `accessMember_terminal`, `writeMember_terminal`, `boundsMember_terminal`,
  `oneHotMember_terminal`: the same for the four members of a ported family.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript MvPolynomial
open BinaryJoltQed.Piop.Hosted (HostedMember MemberShape HostView)

variable {O : OracleBundle} {S : Type}

/-- **A formula member's terminal is its summand at the point**, when every endpoint value is
its column's value at the point.

Read `agree` as: the prover reported each committed column honestly. -/
theorem formulaMember_terminal {n : ℕ} (degrees : Fin n → ℕ) (positive : ∀ round, 0 < degrees round)
    (outputCount : ℕ) {Read : Type} (column : O.Data → Read → MvPolynomial (Fin n) F128)
    (value : PortedEnd → Read → F128) (first : ℕ) (formula : MvPolynomial (Read ⊕ Fin n) F128)
    (outputs : O.Data → (Fin n → F128) → Fin outputCount → F128)
    (fits : ∀ data round, (formulaPolynomial (column data) formula).degreeOf round ≤ degrees round)
    (data : O.Data) (view : HostView n outputCount)
    (agree : ∀ read, value (PortedEnd.ofView first view) read =
      eval view.windowPoint (column data read)) :
    (formulaMember degrees positive outputCount column value first formula outputs
        fits).expectedFinalClaim view =
      eval view.windowPoint
        ((formulaMember degrees positive outputCount column value first formula outputs
          fits).summand data) := by
  change eval _ formula = eval view.windowPoint (aeval (Sum.elim (column data) X) formula)
  clear fits
  induction formula using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    cases i with
    | inl read => simp only [map_mul, hp, eval_X, Sum.elim_inl, aeval_X, agree]
    | inr round => simp only [map_mul, hp, eval_X, Sum.elim_inr, aeval_X]

namespace PortedDescriptor

variable (descriptor : PortedDescriptor O S)

/-- **The grid reads of a ported family are honest**: every grid column's endpoint value is its
column at the member's point. -/
def GridReadsHonest {outputCount : ℕ} (first : ℕ) (data : O.Data)
    (view : HostView (descriptor.laneBits + descriptor.recordBits) outputCount) : Prop :=
  ∀ read, descriptor.gridValue (PortedEnd.ofView first view) read =
    eval view.windowPoint (descriptor.gridColumnOf data read)

/-- **The record reads of a ported family are honest**: every record column's endpoint value is
its column at the member's point. The padding column reads the family's draws `slice`. -/
def RecordReadsHonest (first : ℕ) (slice : descriptor.Draws) (data : O.Data)
    (view : HostView descriptor.recordBits 0) : Prop :=
  ∀ read, descriptor.recordValue (PortedEnd.ofView first view) read =
    eval view.windowPoint (descriptor.recordColumnOf slice data read)

/-- **The increment terminal is the increment summand at the point**, when the grid reads are
honest. The terminal reads the selector and the masked increment from the family's endpoint,
as the write member does. -/
theorem incrementMember_terminal (degrees : Fin (descriptor.laneBits + descriptor.recordBits) → ℕ)
    (positive : ∀ round, 0 < degrees round) (fits : descriptor.IncrementFits degrees)
    (first : ℕ) (statement : S) (data : O.Data)
    (view : HostView (descriptor.laneBits + descriptor.recordBits) 0)
    (honest : descriptor.GridReadsHonest first data view) :
    (descriptor.incrementMember degrees positive fits first statement).expectedFinalClaim view =
      eval view.windowPoint
        ((descriptor.incrementMember degrees positive fits first statement).summand data) := by
  change (∑ f, ∑ π, if descriptor.routes f π then
      descriptor.selectorValue (PortedEnd.ofView first view) f *
        descriptor.wordValue (PortedEnd.ofView first view) f π *
        eval view.windowPoint (gridColumn (descriptor.outWeight statement π)) else 0) =
    eval view.windowPoint (∑ f, ∑ π, descriptor.incrementTerm statement data f π)
  simp only [map_sum]
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun π _ => ?_
  have selector : descriptor.selectorValue (PortedEnd.ofView first view) f =
      eval view.windowPoint (gridColumn (descriptor.selectorTable data f)) := honest (.selector f)
  have word : descriptor.wordValue (PortedEnd.ofView first view) f π =
      eval view.windowPoint
        (gridColumn (laneMask (descriptor.words f π) (descriptor.increment data π))) :=
    honest (.word f π)
  unfold incrementTerm
  split_ifs
  · rw [selector, word, map_mul, map_mul]
  · rw [map_zero]

/-- **The access terminal is the access summand at the point**, when the grid reads are
honest. -/
theorem accessMember_terminal (positive : ∀ round, 0 < descriptor.accessDegrees round)
    (fits : descriptor.AccessFits) (first : ℕ) (statement : S) (slice : descriptor.Draws)
    (data : O.Data)
    (view : HostView (descriptor.laneBits + descriptor.recordBits) descriptor.fieldCount)
    (honest : descriptor.GridReadsHonest first data view) :
    (descriptor.accessMember positive fits first statement slice).expectedFinalClaim view =
      eval view.windowPoint
        ((descriptor.accessMember positive fits first statement slice).summand data) :=
  formulaMember_terminal _ _ _ _ _ _ _ _ _ data view honest

/-- **The write terminal is the write summand at the point**, when the grid reads are honest. -/
theorem writeMember_terminal (positive : ∀ round, 0 < descriptor.writeDegrees round)
    (fits : descriptor.WriteFits) (first : ℕ) (slice : descriptor.Draws) (data : O.Data)
    (view : HostView (descriptor.laneBits + descriptor.recordBits) 0)
    (honest : descriptor.GridReadsHonest first data view) :
    (descriptor.writeMember positive fits first slice).expectedFinalClaim view =
      eval view.windowPoint ((descriptor.writeMember positive fits first slice).summand data) :=
  formulaMember_terminal _ _ _ _ _ _ _ _ _ data view honest

/-- **The bounds terminal is the bounds summand at the point**, when the record reads are
honest. -/
theorem boundsMember_terminal (positive : ∀ round, 0 < descriptor.boundsDegrees round)
    (fits : descriptor.BoundsFits) (first : ℕ) (slice : descriptor.Draws) (data : O.Data)
    (view : HostView descriptor.recordBits 0)
    (honest : descriptor.RecordReadsHonest first slice data view) :
    (descriptor.boundsMember positive fits first slice).expectedFinalClaim view =
      eval view.windowPoint ((descriptor.boundsMember positive fits first slice).summand data) :=
  formulaMember_terminal _ _ _ _ _ _ _ _ _ data view honest

/-- **The one-hot terminal is the one-hot summand at the point**, when the record reads are
honest. -/
theorem oneHotMember_terminal (positive : ∀ round, 0 < descriptor.oneHotDegrees round)
    (fits : descriptor.OneHotFits) (first : ℕ) (statement : S) (slice : descriptor.Draws)
    (data : O.Data) (view : HostView descriptor.recordBits 0)
    (honest : descriptor.RecordReadsHonest first slice data view) :
    (descriptor.oneHotMember positive fits first statement slice).expectedFinalClaim view =
      eval view.windowPoint
        ((descriptor.oneHotMember positive fits first statement slice).summand data) :=
  formulaMember_terminal _ _ _ _ _ _ _ _ _ data view honest

end PortedDescriptor

end BinaryJoltQed.Piop.Reduce.Ports.Ported
