import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.SentReads
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.ClaimTerms

/-!
# The terminals of a ported family agree, from honest reads

A ported family has four hosted claims: the access member, the write member with the residual
term of $\mu'$, the bounds member and the one-hot member. Each terminal reads the endpoint fields
that the access member sent. This file proves that every terminal of the family is its summand
at its point, in two forms.

* From honest reads. If every read that Rust sends from the block at `first` is the value of its
  column at the point, every claim agrees (`ofDescriptor_claims_agree_of_honest`). Rust sends no
  field for an inactive flavour's flag or a one-bit digit's mirror (`SentReads.lean`).
* From the fields. If the block at `first` holds the access member's honest fields, and the
  descriptor's readers find each column's value among them (`FieldsOpenColumns`), every claim
  agrees (`ofDescriptor_claims_agree`).

## Where the fields come from

The host's output language takes every member's output claims at their honest values
(`Hosted.hostOutputLanguage`). Rust returns the access member's fields from the port batch
(`with_port_members`). The verifier turns each field into a tensor claim of the next batch
(`PortClaims::new_fused`). That batch reduces the claims to openings of the committed columns.
So the fields are honest once those openings are checked. The model must still supply the
reader law `FieldsOpenColumns`: the readers pick each column's opening out of the fields.

## Main definitions

* `PortedDescriptor.FieldsOpenColumns`: the readers find each sent column's value in the
  honest fields.

## Main statements

* `residualClaim_termAgrees`: the write member with the residual term agrees when both parts do.
* `PortedDescriptor.ofDescriptor_claims_agree_of_honest`: honest reads give agreement.
* `PortedDescriptor.ofDescriptor_claims_agree`: the reader law gives agreement.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript MvPolynomial
open BinaryJoltQed.Piop.Hosted (HostedMember HostView tailPoint)

variable {O : OracleBundle} {S : Type}

/-- **The write member with the residual term agrees when both parts do.** Its terminal adds
$\mu'$ times the increment terminal to the write terminal. Its summand adds $\mu'$ times the
increment summand to the write summand.

Read `incrementAgrees` as: the increment terminal, in the write member's view, is the increment
summand at the point. -/
theorem residualClaim_termAgrees (write : HostedClaim O) (increment : HostedMember O write.shape)
    (muPrime residual : F128) (data : O.Data) {n : ℕ} (point : Fin n → F128)
    (nativeValues : List F128) (blocks : List (List F128))
    (writeAgrees : ClaimTermAgrees data point nativeValues blocks write)
    (incrementAgrees : increment.expectedFinalClaim
        ⟨tailPoint write.shape.windowLength point,
          write.member.outputs data (tailPoint write.shape.windowLength point), List.ofFn point,
          nativeValues, blocks⟩ =
      eval (tailPoint write.shape.windowLength point) (increment.summand data)) :
    ClaimTermAgrees data point nativeValues blocks
      (residualClaim write increment muPrime residual) := by
  intro defers
  -- Restate the goal over `write.shape`, so that the rewrites match the premises.
  change write.member.expectedFinalClaim
        ⟨tailPoint write.shape.windowLength point,
          write.member.outputs data (tailPoint write.shape.windowLength point), List.ofFn point,
          nativeValues, blocks⟩ +
      muPrime * increment.expectedFinalClaim
        ⟨tailPoint write.shape.windowLength point,
          write.member.outputs data (tailPoint write.shape.windowLength point), List.ofFn point,
          nativeValues, blocks⟩ =
    eval (tailPoint write.shape.windowLength point)
      (write.member.summand data + C muPrime * increment.summand data)
  rw [map_add, map_mul, eval_C, writeAgrees defers, incrementAgrees]

namespace PortedDescriptor

variable {descriptor : PortedDescriptor O S}

/-- **The endpoint fields open the columns that the terminals read.** At every host point long
enough for the family's window, the readers applied to the honest fields give each sent
column's value at the member's point.

How to read it. The access member sends `fieldValues data β x`, at its point `x`, the last
`laneBits + recordBits` coordinates of the host's point. Here `β` are the mirror draws in the
family's draws `slice`. A grid read must give its grid column at `x`. A record read must give
its record column at the last `recordBits` coordinates. Only the reads that Rust sends count
(`GridSent`, `RecordSent`). `shape` says the members read selectors only of active flavours.

Why it is a law. The descriptor's readers and fields are parameters of its geometry. Rust lays
out the fields by the family's endpoint plan, and each reader names a field of that plan. This
law says the two layouts match.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::with_port_members`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/claims.rs::tensor_claims_with` -/
structure FieldsOpenColumns (descriptor : PortedDescriptor O S) : Prop where
  /-- Routed ports and padding flavours are active. -/
  shape : descriptor.SentShape
  /-- A sent grid read of the honest fields is its grid column at the member's point. -/
  grid : ∀ (slice : descriptor.Draws) data {n : ℕ} (point : Fin n → F128),
    descriptor.laneBits + descriptor.recordBits ≤ n → ∀ read, descriptor.GridSent read →
      descriptor.gridValue
        ⟨List.ofFn (descriptor.fieldValues data (descriptor.mirrorCoefficients slice)
          (tailPoint (descriptor.laneBits + descriptor.recordBits) point)), List.ofFn point⟩
        read =
      eval (tailPoint (descriptor.laneBits + descriptor.recordBits) point)
        (descriptor.gridColumnOf data read)
  /-- A sent record read of the honest fields is its record column at the record point. -/
  record : ∀ (slice : descriptor.Draws) data {n : ℕ} (point : Fin n → F128),
    descriptor.laneBits + descriptor.recordBits ≤ n → ∀ read, descriptor.RecordSent read →
      descriptor.recordValue
        ⟨List.ofFn (descriptor.fieldValues data (descriptor.mirrorCoefficients slice)
          (tailPoint (descriptor.laneBits + descriptor.recordBits) point)), List.ofFn point⟩
        read =
      eval (tailPoint descriptor.recordBits point) (descriptor.recordColumnOf slice data read)

/-- **Honest reads make every terminal of a ported family agree.** Every claim of the family
is its summand at its point, when the block at `first` reads honestly.

How to read it. `blocks` are the output blocks the host reports, and `first` the index of the
family's access member. `grid` and `record` are `GridReadsSent` and `RecordReadsSent` for
every member's view at the host point `point`. The members read the draws with $\mu'$ cleared,
so the record columns take those draws. `shape` says the members read selectors only of active
flavours. -/
theorem ofDescriptor_claims_agree_of_honest (laws : descriptor.DegreeLaws)
    (shape : descriptor.SentShape) (statement : S)
    (slice : descriptor.Draws) (first : ℕ) (data : O.Data) {n : ℕ} (point : Fin n → F128)
    (nativeValues : List F128) (blocks : List (List F128))
    (grid : ∀ read, descriptor.GridSent read →
      descriptor.gridValue ⟨blocks.getD first [], List.ofFn point⟩ read =
      eval (tailPoint (descriptor.laneBits + descriptor.recordBits) point)
        (descriptor.gridColumnOf data read))
    (record : ∀ read, descriptor.RecordSent read →
      descriptor.recordValue ⟨blocks.getD first [], List.ofFn point⟩ read =
      eval (tailPoint descriptor.recordBits point)
        (descriptor.recordColumnOf ((PortedFamily.ofDescriptor descriptor laws).clear slice) data
          read)) :
    ∀ c ∈ (PortedFamily.ofDescriptor descriptor laws).claims statement slice first,
      ClaimTermAgrees data point nativeValues blocks c := by
  intro c listed
  simp only [PortedFamily.claims, PortedFamily.ofDescriptor, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl
  · intro _
    refine descriptor.accessMember_terminal_of_sent _ _ first statement _ data _ ?_
    exact grid
  · refine residualClaim_termAgrees _ _ _ _ data point nativeValues blocks ?_ ?_
    · intro _
      refine descriptor.writeMember_terminal_of_sent shape _ _ first _ data _ ?_
      exact grid
    · refine descriptor.incrementMember_terminal_of_sent shape _ laws.writePositive
        laws.incrementFits first statement data _ ?_
      exact grid
  · intro _
    refine descriptor.boundsMember_terminal_of_sent _ _ first _ data _ ?_
    exact record
  · intro _
    refine descriptor.oneHotMember_terminal_of_sent shape _ _ first statement _ data _ ?_
    exact record

/-- **The reader law makes every terminal of a ported family agree.** If the block at `first`
holds the access member's honest fields, every claim of the family is its summand at its point.

Why each premise is there:
* `opens`: the readers find each column's value in the honest fields.
* `fits`: the host's point is long enough for the family's window, as in any host that runs
  the family (`windowLength_le_hostRounds`).
* `block`: the block at `first` is the access member's honest output, at the draws with
  $\mu'$ cleared. -/
theorem ofDescriptor_claims_agree (laws : descriptor.DegreeLaws)
    (opens : descriptor.FieldsOpenColumns) (statement : S) (slice : descriptor.Draws) (first : ℕ)
    (data : O.Data) {n : ℕ} (point : Fin n → F128)
    (fits : descriptor.laneBits + descriptor.recordBits ≤ n) (nativeValues : List F128)
    (blocks : List (List F128))
    (block : blocks.getD first [] = List.ofFn (descriptor.fieldValues data
      (descriptor.mirrorCoefficients ((PortedFamily.ofDescriptor descriptor laws).clear slice))
      (tailPoint (descriptor.laneBits + descriptor.recordBits) point))) :
    ∀ c ∈ (PortedFamily.ofDescriptor descriptor laws).claims statement slice first,
      ClaimTermAgrees data point nativeValues blocks c :=
  ofDescriptor_claims_agree_of_honest laws opens.shape statement slice first data point
    nativeValues blocks
    (by rw [block]; exact opens.grid _ data point fits)
    (by rw [block]; exact opens.record _ data point fits)

end PortedDescriptor

end BinaryJoltQed.Piop.Reduce.Ports.Ported
