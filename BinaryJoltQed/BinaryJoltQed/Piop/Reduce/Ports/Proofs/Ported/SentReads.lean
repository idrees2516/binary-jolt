import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Terminals

/-!
# The terminals of a ported family need only the reads Rust sends

Rust sends no field for an inactive flavour's flag, no word form for a port without an output
view, and no direct or mirrored read for a digit of one bit. The members' formulas never use
these reads. An inactive flavour's selector sits under a port with no words, a word form only
under a routed port, and an unmirrored digit has mirror weight zero. This file proves
that each terminal of the family is its summand when only the sent reads are honest.

## Main definitions

* `PortedDescriptor.ActiveFlavour`: a flavour with words on some port.
* `PortedDescriptor.GridSent`, `RecordSent`: the reads whose fields Rust sends.
* `PortedDescriptor.SentShape`: routed ports and padding flavours are active.

## Main statements

* `formulaMember_terminal_of_sent`: a formula member agrees when the reads it uses are honest.
* `PortedDescriptor.accessMember_terminal_of_sent` and its siblings for the other members.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript MvPolynomial
open BinaryJoltQed.Piop.Hosted (HostedMember MemberShape HostView)

variable {O : OracleBundle} {S : Type}

/-- **A formula member's terminal is its summand at the point**, when the reads it uses are
honest.

How to read it. `Sent` marks the reads whose endpoint values are honest. `invariant` says the
formula takes the same value under two valuations that agree on the sent reads and the window.
`agree` says every sent read is its column's value at the point. -/
theorem formulaMember_terminal_of_sent {n : ℕ} (degrees : Fin n → ℕ)
    (positive : ∀ round, 0 < degrees round) (outputCount : ℕ) {Read : Type}
    (column : O.Data → Read → MvPolynomial (Fin n) F128) (value : PortedEnd → Read → F128)
    (first : ℕ) (formula : MvPolynomial (Read ⊕ Fin n) F128)
    (outputs : O.Data → (Fin n → F128) → Fin outputCount → F128)
    (fits : ∀ data round,
      (formulaPolynomial (column data) formula).degreeOf round ≤ degrees round)
    (Sent : Read → Prop)
    (invariant : ∀ x y : Read ⊕ Fin n → F128, (∀ r, Sent r → x (.inl r) = y (.inl r)) →
      (∀ i, x (.inr i) = y (.inr i)) → eval x formula = eval y formula)
    (data : O.Data) (view : HostView n outputCount)
    (agree : ∀ read, Sent read → value (PortedEnd.ofView first view) read =
      eval view.windowPoint (column data read)) :
    (formulaMember degrees positive outputCount column value first formula outputs
        fits).expectedFinalClaim view =
      eval view.windowPoint
        ((formulaMember degrees positive outputCount column value first formula outputs
          fits).summand data) := by
  classical
  let patched : PortedEnd → Read → F128 := fun e r =>
    if Sent r then value e r else eval view.windowPoint (column data r)
  have honest := formulaMember_terminal degrees positive outputCount column patched first formula
    outputs fits data view fun r => by
      by_cases hr : Sent r
      · simp only [patched, ite_eq_left hr, agree r hr]
      · simp only [patched, ite_eq_right hr]
  refine Eq.trans ?_ honest
  change eval (Sum.elim (value (PortedEnd.ofView first view)) view.windowPoint) formula =
    eval (Sum.elim (patched (PortedEnd.ofView first view)) view.windowPoint) formula
  exact invariant _ _ (fun r hr => by simp [patched, hr]) fun _ => rfl

namespace PortedDescriptor

variable (descriptor : PortedDescriptor O S)

/-- **An active flavour**: one with words on some port. Rust sends only active flavours' flags.

`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::grouped` -/
def ActiveFlavour (f : Fin descriptor.flavours) : Prop :=
  ∃ π, 0 < descriptor.words f π

/-- **The grid reads that Rust sends**: every read but an inactive flavour's selector, the word
form of a port without an output view, and the value endpoint's cycle digits of a family that
does not write. Only a routed port stores an increment, so only it has a word form. Rust reads
the value endpoint $r_5$ only when some used port has an output view.

`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::grouped`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::word_functionals`,
`direction.rs::PortLowering::increment_forms` -/
def GridSent : descriptor.GridRead → Prop
  | .selector f => descriptor.ActiveFlavour f
  | .word f π => descriptor.routes f π = true
  | .cycle .value _ => ∃ f π, 0 < descriptor.words f π ∧ descriptor.routes f π = true
  | _ => True

/-- **The record reads that Rust sends**: every read but an inactive flavour's selector, the
direct and mirrored reads of an unmirrored digit, and the padding read of an unpadded base. -/
def RecordSent : descriptor.RecordRead → Prop
  | .selector f => descriptor.ActiveFlavour f
  | .direct π u => descriptor.baseMirrored π u = true
  | .mirror π u => descriptor.baseMirrored π u = true
  | .padding π => descriptor.basePadded π = true
  | _ => True

/-- **Routed ports and padding flavours are active.** The write and increment members read a
selector only on a routed port, and the one-hot member only for a padding flavour. These laws
make those selectors sent ones. -/
structure SentShape : Prop where
  /-- A routed port has words. -/
  routed : ∀ f π, descriptor.routes f π = true → 0 < descriptor.words f π
  /-- A padding flavour of a port has words on it. -/
  padding : ∀ π, ∀ f ∈ descriptor.paddingFlavours π, 0 < descriptor.words f π

variable {descriptor}

/-! ### Formulas under valuations that agree on the sent reads -/

section Congr

variable {σ : Type} {x y : σ → F128}

/-- Two valuations that agree on both factors agree on the product. -/
theorem eval_mul_congr {a b : MvPolynomial σ F128} (ha : eval x a = eval y a)
    (hb : eval x b = eval y b) : eval x (a * b) = eval y (a * b) := by
  simp only [map_mul, ha, hb]

/-- Two valuations that agree on both terms agree on the sum. -/
theorem eval_add_congr {a b : MvPolynomial σ F128} (ha : eval x a = eval y a)
    (hb : eval x b = eval y b) : eval x (a + b) = eval y (a + b) := by
  simp only [map_add, ha, hb]

/-- Two valuations that agree on every term agree on the sum. -/
theorem eval_sum_congr {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ F128)
    (h : ∀ i ∈ s, eval x (f i) = eval y (f i)) :
    eval x (∑ i ∈ s, f i) = eval y (∑ i ∈ s, f i) := by
  simp only [map_sum]
  exact Finset.sum_congr rfl h

/-- Two valuations that agree on every factor agree on the product. -/
theorem eval_prod_congr {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ F128)
    (h : ∀ i ∈ s, eval x (f i) = eval y (f i)) :
    eval x (∏ i ∈ s, f i) = eval y (∏ i ∈ s, f i) := by
  simp only [map_prod]
  exact Finset.prod_congr rfl h

/-- Every valuation gives a constant its value. -/
theorem eval_C_congr (a : F128) : eval x (C a : MvPolynomial σ F128) = eval y (C a) := by
  simp only [eval_C]

/-- Every valuation gives zero the value zero. -/
theorem eval_zero_congr : eval x (0 : MvPolynomial σ F128) = eval y 0 := by
  simp only [map_zero]

end Congr

/-- A read variable at two valuations that agree on it. -/
theorem eval_readVariable_congr {Read : Type} {n : ℕ} {x y : Read ⊕ Fin n → F128} {r : Read}
    (h : x (.inl r) = y (.inl r)) :
    eval x (readVariable (windowLength := n) r) = eval y (readVariable r) := by
  simp only [readVariable, eval_X, h]

/-- A public factor at a valuation reads only the window. -/
theorem eval_publicFactor_congr {Read : Type} {n : ℕ} (polynomial : MvPolynomial (Fin n) F128)
    {x y : Read ⊕ Fin n → F128} (window : ∀ i, x (.inr i) = y (.inr i)) :
    eval x (publicFactor polynomial) = eval y (publicFactor polynomial) := by
  have same : x ∘ Sum.inr = y ∘ Sum.inr := funext window
  simp only [publicFactor, eval_rename, same]

section Grid

variable {x y : descriptor.GridRead ⊕ Fin (descriptor.laneBits + descriptor.recordBits) → F128}
  (sent : ∀ r, descriptor.GridSent r → x (.inl r) = y (.inl r))
  (window : ∀ i, x (.inr i) = y (.inr i))
include sent

/-- The cycle prefix reads only sent reads, when its endpoint's digits are sent. -/
theorem eval_cyclePrefix_congr (point : CycleEndpoint)
    (listed : ∀ u, descriptor.GridSent (.cycle point u)) :
    eval x (descriptor.cyclePrefix point) = eval y (descriptor.cyclePrefix point) :=
  eval_prod_congr _ _ fun _ _ => eval_readVariable_congr (sent _ (listed _))

/-- The head reads only sent reads. -/
theorem eval_headSum_congr (π : Fin descriptor.ports) :
    eval x (descriptor.headSum π) = eval y (descriptor.headSum π) :=
  eval_sum_congr _ _ fun _ _ =>
    eval_prod_congr _ _ fun _ _ => eval_readVariable_congr (sent _ trivial)

include window

/-- **The access formula reads only sent grid reads.** -/
theorem eval_accessFormula_congr (statement : S) :
    eval x (descriptor.accessFormula statement) = eval y (descriptor.accessFormula statement) := by
  refine eval_sum_congr _ _ fun f _ => eval_sum_congr _ _ fun π _ => ?_
  split_ifs with h
  · have mask : eval x (descriptor.maskFactor (descriptor.words f π)) =
        eval y (descriptor.maskFactor (descriptor.words f π)) := by
      unfold maskFactor
      split_ifs
      · exact eval_publicFactor_congr _ window
      · simp only [map_one]
    exact eval_mul_congr (eval_mul_congr (eval_mul_congr (eval_mul_congr (eval_mul_congr
      (eval_C_congr _) (eval_publicFactor_congr _ window)) mask)
      (eval_readVariable_congr (sent (.selector f) ⟨π, h⟩)))
      (eval_cyclePrefix_congr sent .read fun _ => trivial)) (eval_headSum_congr sent π)
  · exact eval_zero_congr

omit window in
/-- **The write formula reads only sent grid reads**, when routed ports have words. -/
theorem eval_writeFormula_congr (shape : descriptor.SentShape) (slice : descriptor.Draws) :
    eval x (descriptor.writeFormula slice) = eval y (descriptor.writeFormula slice) := by
  refine eval_sum_congr _ _ fun f _ => eval_sum_congr _ _ fun π _ => ?_
  by_cases h : descriptor.routes f π = true
  · rw [ite_eq_left h]
    have muTerm : eval x (if descriptor.protects then
          C (slice descriptor.muIndex) * descriptor.cyclePrefix .read else 0) =
        eval y (if descriptor.protects then
          C (slice descriptor.muIndex) * descriptor.cyclePrefix .read else 0) := by
      split_ifs
      · exact eval_mul_congr (eval_C_congr _) (eval_cyclePrefix_congr sent .read fun _ => trivial)
      · exact eval_zero_congr
    exact eval_mul_congr (eval_mul_congr (eval_mul_congr
      (eval_readVariable_congr (sent (.selector f) ⟨π, shape.routed f π h⟩))
      (eval_readVariable_congr (sent (.word f π) h)))
      (eval_add_congr (eval_cyclePrefix_congr sent .value fun _ => ⟨f, π, shape.routed f π h, h⟩)
        muTerm)) (eval_headSum_congr sent π)
  · rw [ite_eq_right h]
    exact eval_zero_congr

end Grid

section Record

variable {x y : descriptor.RecordRead ⊕ Fin descriptor.recordBits → F128}
  (sent : ∀ r, descriptor.RecordSent r → x (.inl r) = y (.inl r))
  (window : ∀ i, x (.inr i) = y (.inr i))
include sent window

/-- **The bounds formula reads only sent record reads.** -/
theorem eval_boundsFormula_congr (slice : descriptor.Draws) :
    eval x (descriptor.boundsFormula slice) = eval y (descriptor.boundsFormula slice) := by
  refine eval_sum_congr _ _ fun f _ => eval_sum_congr _ _ fun π _ => ?_
  split_ifs with h
  · exact eval_sum_congr _ _ fun _ _ => eval_mul_congr (eval_mul_congr (eval_mul_congr
      (eval_C_congr _) (eval_publicFactor_congr _ window))
      (eval_readVariable_congr (sent (.selector f) ⟨π, h⟩)))
      (eval_prod_congr _ _ fun _ _ => eval_readVariable_congr (sent _ trivial))
  · exact eval_zero_congr

/-- **The one-hot formula reads only sent record reads**, when padding flavours are active. An
unmirrored digit has mirror weight zero, so its direct and mirrored reads do not count. -/
theorem eval_oneHotFormula_congr (shape : descriptor.SentShape) (statement : S)
    (slice : descriptor.Draws) :
    eval x (descriptor.oneHotFormula statement slice) =
      eval y (descriptor.oneHotFormula statement slice) := by
  refine eval_sum_congr _ _ fun π _ => eval_mul_congr (eval_publicFactor_congr _ window)
    (eval_add_congr (eval_add_congr (eval_sum_congr _ _ fun u _ => ?_) (eval_C_congr _)) ?_)
  · by_cases mirrored : descriptor.baseMirrored π u = true
    · exact eval_mul_congr (eval_mul_congr (eval_C_congr _)
        (eval_readVariable_congr (sent (.direct π u) mirrored)))
        (eval_readVariable_congr (sent (.mirror π u) mirrored))
    · simp [mirrorWeight, mirrored]
  · split_ifs with padded
    · exact eval_add_congr (eval_readVariable_congr (sent (.padding π) padded))
        (eval_sum_congr _ _ fun f listed => eval_mul_congr
          (eval_readVariable_congr (sent (.padding π) padded))
          (eval_readVariable_congr (sent (.selector f) ⟨π, shape.padding π f listed⟩)))
    · exact eval_zero_congr

end Record

/-- **The grid reads Rust sends are honest**: every sent grid column's endpoint value is its
column at the member's point. -/
def GridReadsSent {outputCount : ℕ} (first : ℕ) (data : O.Data)
    (view : HostView (descriptor.laneBits + descriptor.recordBits) outputCount) : Prop :=
  ∀ read, descriptor.GridSent read → descriptor.gridValue (PortedEnd.ofView first view) read =
    eval view.windowPoint (descriptor.gridColumnOf data read)

/-- **The record reads Rust sends are honest**, at the family's draws `slice`. -/
def RecordReadsSent (first : ℕ) (slice : descriptor.Draws) (data : O.Data)
    (view : HostView descriptor.recordBits 0) : Prop :=
  ∀ read, descriptor.RecordSent read → descriptor.recordValue (PortedEnd.ofView first view) read =
    eval view.windowPoint (descriptor.recordColumnOf slice data read)

/-- **The increment terminal agrees when the sent grid reads are honest**, and routed ports have
words. It reads a selector and a word form only on a routed port. -/
theorem incrementMember_terminal_of_sent (shape : descriptor.SentShape)
    (degrees : Fin (descriptor.laneBits + descriptor.recordBits) → ℕ)
    (positive : ∀ round, 0 < degrees round) (fits : descriptor.IncrementFits degrees)
    (first : ℕ) (statement : S) (data : O.Data)
    (view : HostView (descriptor.laneBits + descriptor.recordBits) 0)
    (honest : descriptor.GridReadsSent first data view) :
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
  unfold incrementTerm
  split_ifs with h
  · have selector : descriptor.selectorValue (PortedEnd.ofView first view) f =
        eval view.windowPoint (gridColumn (descriptor.selectorTable data f)) :=
      honest (.selector f) ⟨π, shape.routed f π h⟩
    have word : descriptor.wordValue (PortedEnd.ofView first view) f π =
        eval view.windowPoint
          (gridColumn (laneMask (descriptor.words f π) (descriptor.increment data π))) :=
      honest (.word f π) h
    rw [selector, word, map_mul, map_mul]
  · rw [map_zero]

/-- **The access terminal agrees when the sent grid reads are honest.** -/
theorem accessMember_terminal_of_sent (positive : ∀ round, 0 < descriptor.accessDegrees round)
    (fits : descriptor.AccessFits) (first : ℕ) (statement : S) (slice : descriptor.Draws)
    (data : O.Data)
    (view : HostView (descriptor.laneBits + descriptor.recordBits) descriptor.fieldCount)
    (honest : descriptor.GridReadsSent first data view) :
    (descriptor.accessMember positive fits first statement slice).expectedFinalClaim view =
      eval view.windowPoint
        ((descriptor.accessMember positive fits first statement slice).summand data) :=
  formulaMember_terminal_of_sent _ _ _ _ _ _ _ _ _ descriptor.GridSent
    (fun _ _ sent window => eval_accessFormula_congr sent window statement) data view honest

/-- **The write terminal agrees when the sent grid reads are honest**, and routed ports have
words. -/
theorem writeMember_terminal_of_sent (shape : descriptor.SentShape)
    (positive : ∀ round, 0 < descriptor.writeDegrees round)
    (fits : descriptor.WriteFits) (first : ℕ) (slice : descriptor.Draws) (data : O.Data)
    (view : HostView (descriptor.laneBits + descriptor.recordBits) 0)
    (honest : descriptor.GridReadsSent first data view) :
    (descriptor.writeMember positive fits first slice).expectedFinalClaim view =
      eval view.windowPoint ((descriptor.writeMember positive fits first slice).summand data) :=
  formulaMember_terminal_of_sent _ _ _ _ _ _ _ _ _ descriptor.GridSent
    (fun _ _ sent _ => eval_writeFormula_congr sent shape slice) data view honest

/-- **The bounds terminal agrees when the sent record reads are honest.** -/
theorem boundsMember_terminal_of_sent (positive : ∀ round, 0 < descriptor.boundsDegrees round)
    (fits : descriptor.BoundsFits) (first : ℕ) (slice : descriptor.Draws) (data : O.Data)
    (view : HostView descriptor.recordBits 0)
    (honest : descriptor.RecordReadsSent first slice data view) :
    (descriptor.boundsMember positive fits first slice).expectedFinalClaim view =
      eval view.windowPoint ((descriptor.boundsMember positive fits first slice).summand data) :=
  formulaMember_terminal_of_sent _ _ _ _ _ _ _ _ _ descriptor.RecordSent
    (fun _ _ sent window => eval_boundsFormula_congr sent window slice) data view honest

/-- **The one-hot terminal agrees when the sent record reads are honest**, and padding flavours
are active. -/
theorem oneHotMember_terminal_of_sent (shape : descriptor.SentShape)
    (positive : ∀ round, 0 < descriptor.oneHotDegrees round)
    (fits : descriptor.OneHotFits) (first : ℕ) (statement : S) (slice : descriptor.Draws)
    (data : O.Data) (view : HostView descriptor.recordBits 0)
    (honest : descriptor.RecordReadsSent first slice data view) :
    (descriptor.oneHotMember positive fits first statement slice).expectedFinalClaim view =
      eval view.windowPoint
        ((descriptor.oneHotMember positive fits first statement slice).summand data) :=
  formulaMember_terminal_of_sent _ _ _ _ _ _ _ _ _ descriptor.RecordSent
    (fun _ _ sent window => eval_oneHotFormula_congr sent window shape statement slice) data view
    honest

end PortedDescriptor

end BinaryJoltQed.Piop.Reduce.Ports.Ported
