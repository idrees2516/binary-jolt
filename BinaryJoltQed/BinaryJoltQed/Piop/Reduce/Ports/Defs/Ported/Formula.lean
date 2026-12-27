import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.Descriptor

/-!
# Members of a ported family as product formulas, and the draws they read

Rust plans each member of a ported family as a list of products. A product multiplies a
coefficient, public columns and committed columns
(`crates/binary-jolt-verifier/src/stages/reduce/ports/builder.rs::Builder::term`). This
file states such a member once. Its summand substitutes each committed column into a formula.
Its terminal evaluates the same formula on the values read from the family's endpoint.

The family's draws come in the order of `portedGroups`: $\mu$ for a protected writer, $\mu'$,
the record point $\tau_P$, one $\eta_\pi$ per port, then the mirror coefficients.

## Main definitions

* `formulaMember`: a hosted member from a formula, its columns and its endpoint values.
* `PortedDescriptor.Draws` and the indices `muIndex`, `tauIndex`, `etaIndex`, `mirrorIndex`.
* `PortedDescriptor.mirrorCoefficients`: the family's mirror and padding draws.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript MvPolynomial
open BinaryJoltQed.Piop.Hosted (HostedMember MemberShape HostView)
open General (groupDrawCount)

variable {O : OracleBundle} {S : Type}

/-- **A hosted member from a product formula.** Its summand substitutes each committed column
into `formula`. Its terminal evaluates `formula` on the endpoint values at the member's point.

How to read it. `column data read` is the polynomial of a committed column. `value` reads that
column's value from the family's endpoint, located by `first`, the index of the family's first
member. `outputs` are the fields that the member sends, if it is the first member. The premise
`fits` says the summand respects the round degrees, as the host requires.

`crates/binary-jolt-verifier/src/stages/reduce/ports/builder.rs::Builder::finish` -/
def formulaMember {n : ℕ} (degrees : Fin n → ℕ) (positive : ∀ round, 0 < degrees round)
    (outputCount : ℕ) {Read : Type} (column : O.Data → Read → MvPolynomial (Fin n) F128)
    (value : PortedEnd → Read → F128) (first : ℕ) (formula : MvPolynomial (Read ⊕ Fin n) F128)
    (outputs : O.Data → (Fin n → F128) → Fin outputCount → F128)
    (fits : ∀ data round, (formulaPolynomial (column data) formula).degreeOf round ≤ degrees round) :
    HostedMember O ⟨n, degrees, positive, outputCount, false⟩ where
  summand data := formulaPolynomial (column data) formula
  degreeOf_summand_le := fits
  outputs := outputs
  expectedFinalClaim view :=
    eval (Sum.elim (value (PortedEnd.ofView first view)) view.windowPoint) formula

namespace PortedDescriptor

variable (descriptor : PortedDescriptor O S)

/-- The number of draws of the family: $\mu$, $\mu'$, $\tau_P$, the $\eta_\pi$ and the mirrors. -/
abbrev drawCount : ℕ :=
  groupDrawCount (portedGroups descriptor.protects descriptor.recordBits descriptor.ports
    descriptor.mirrorDraws)

/-- The family's draws, in Rust's draw order. -/
abbrev Draws : Type := Fin descriptor.drawCount → F128

/-- The family draws $\mu$ and $\mu'$, then $\tau_P$, the $\eta_\pi$ and the mirrors. -/
theorem drawCount_eq : descriptor.drawCount = descriptor.protects.toNat + 1 +
    descriptor.recordBits + descriptor.ports + descriptor.mirrorDraws := by
  simp only [drawCount, groupDrawCount, portedGroups, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Ledger.GroupKind.len]
  omega

/-- **The place of $\mu$**, the first draw. Only a protected writer reads it.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/draws.rs::draw_parameters` -/
def muIndex : Fin descriptor.drawCount :=
  ⟨0, by rw [drawCount_eq]; omega⟩

/-- **The place of coordinate `i` of the record point $\tau_P$**, after $\mu$ and $\mu'$.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/draws.rs::draw_parameters` -/
def tauIndex (i : Fin descriptor.recordBits) : Fin descriptor.drawCount :=
  ⟨descriptor.protects.toNat + 1 + i, by rw [drawCount_eq]; omega⟩

/-- **The place of $\eta_\pi$**, after the record point.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/draws.rs::draw_parameters` -/
def etaIndex (π : Fin descriptor.ports) : Fin descriptor.drawCount :=
  ⟨descriptor.protects.toNat + 1 + descriptor.recordBits + π, by rw [drawCount_eq]; omega⟩

/-- **The place of mirror coefficient `m`**, after the $\eta_\pi$.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/draws.rs::draw_parameters` -/
def mirrorIndex (m : Fin descriptor.mirrorDraws) : Fin descriptor.drawCount :=
  ⟨descriptor.protects.toNat + 1 + descriptor.recordBits + descriptor.ports + m, by
    rw [drawCount_eq]; omega⟩

/-- **The family's mirror draws** $(\beta_u, \beta''_u)$ in the family's draws, in order.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/draws.rs::draw_parameters` -/
def mirrorCoefficients (slice : descriptor.Draws) : Fin descriptor.mirrorDraws → F128 :=
  fun m => slice (descriptor.mirrorIndex m)

/-- The record point $\tau_P$ in the family's draws. -/
def recordPoint (slice : descriptor.Draws) : Fin descriptor.recordBits → F128 :=
  fun i => slice (descriptor.tauIndex i)

end PortedDescriptor

end BinaryJoltQed.Piop.Reduce.Ports.Ported
