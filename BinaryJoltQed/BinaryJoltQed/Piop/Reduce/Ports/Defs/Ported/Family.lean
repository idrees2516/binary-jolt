import BinaryJoltQed.Piop.Reduce.Ports.Defs.General

/-!
# The ported port families and their increment residual

A *ported* family is a Keccak partition or an Xbigint class in batch `reduce.ports`. Unlike the
two crossing families, it has a port with a written output. The bridge then sends one increment
claim $c_{\Delta,P}$ for the family. The port batch checks that claim inside the family's write
member, under one more draw $\mu'$. This file states such a family as a port-family contract.

## What Rust does

Both kinds of family have written ports. A Keccak state port is `ReadWrite`
(`crates/binary-jolt-arith/src/keccak.rs::KeccakCall::port`, `:127`, `KeccakF` port A). An Xbigint
class writes its result. A port with an output view leaves an increment residual
(`stages/reduce/ports/direction.rs::FamilyLowering::increment_residual`;
`direction.rs::routes_output`).

*Draws.* The batch draws every family's parameters in key order, after one grind
(`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/draws.rs::draw_parameters`).
Per family the order is: the cycle mirrors of a straddle family (none here), then $\mu$ if the
family is a protected writer, then $\mu'$, then the record point $\tau_P$, then one $\eta_\pi$
per port, then the port mirror pairs. The groups for pricing are, in that order, `linear 0`,
`linear (protected + 1)`, `point τ`, `linear bounds` and `linear mirror`
(`draws.rs::family_parameter_groups`). So $\mu$ and $\mu'$ share one linear group. The
family is protected when it writes and the read section has writers
(`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::PortFamily::parameters`).

*Members.* In key order, the members are `PortAccess`, `PortWrite`, `PortBounds` and
`PortOneHot` (`members.rs::PortFamily::members`). The targets are
(`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/members.rs::member_target`):

* `PortAccess`: $RA_P(a_{\rm ram}, r_4)$, the summand $\sum_\pi \omega_{P,\pi}\,\Phi_{r_4} H_\pi$
  (`ports/members.rs::PortFamily::access`).
* `PortWrite`: $WA_P(a_{\rm ram}, b, r_5) + \mu\, WA_P(a_{\rm ram}, b, r_4) + \mu'\, c_{\Delta,P}$
  (`batch/members.rs::member_target`, `:177-180`). Its summand is
  $\sum_\pi W_\pi((\Phi_{r_5} + \mu\Phi_{r_4}) H_\pi + \mu'\,\omega_{{\rm Out},\pi})$
  (`ports/members.rs::PortFamily::write`). The $\mu'$ term is the selector times the
  increment word times the pushed `Out` weight (`ports/members.rs::plan_write`).
* `PortBounds` and `PortOneHot`: target zero, at the record point $\tau_P$.

The batch reads $c_{\Delta,P}$ from the bridge's pushed weights
(`batch/pipeline.rs::PortBatchInputs::new`). Only $\mu'$ multiplies it, and only the write member
reads $\mu'$.

*Fields and terminals.* As for every family, the first member sends the family's endpoint
fields once. Each member's terminal reads that block
(`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/carrier.rs::with_port_members`). The
batch rejects a deferred terminal.

## How the Lean reads it

`PortFamilyContract` can express the residual: the claim $c_{\Delta,P}$ is part of the batch
statement, and the write member's target reads it. No field is missing. A `PortedFamily` gives
the family's members without the residual term. Those parts see the slice with $\mu'$ set to
zero, so by construction they do not read $\mu'$. `PortedFamily.contract` adds the residual
term to the write member.

The Keccak and Xbigint families are modeled through their descriptors, `keccakDescriptor` and
`bigintDescriptor`. `PortedFamily.ofDescriptor` turns a descriptor into a `PortedFamily`. Its
increment summand is the descriptor's, which sums to the family's true increment under the
descriptor's laws (`PortedDescriptor.cubeSum_incrementSummand`).

## Main definitions

* `portedGroups`, `muPrimeIndex`: the challenge groups of a ported family and the place of $\mu'$.
* `residualClaim`: the write member with the term $\mu'$ times the increment summand.
* `PortedFamily`, `PortedFamily.claims`, `PortedFamily.contract`: the ported family.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript MvPolynomial
open BinaryJoltQed.Piop.Hosted (HostedMember MemberShape)
open General (PortFamilyContract groupDrawCount)

variable {O : OracleBundle} {S : Type}

/-- **The challenge groups of a ported family**, in draw order. There are no cycle mirrors.
Then $\mu$ (if protected) and $\mu'$ form one linear group. Then come the record point, the
port coefficients $\eta_\pi$ and the mirror coefficients.

Read `protects` as "the family is a protected writer", `tau` as the number of record bits,
`bounds` as the number of ports and `mirror` as the number of mirror draws.

`batch/draws.rs::family_parameter_groups` -/
def portedGroups (protects : Bool) (tau bounds mirror : ℕ) : List Ledger.GroupKind :=
  [.linear 0, .linear (protects.toNat + 1), .point tau, .linear bounds, .linear mirror]

/-- **The place of $\mu'$ in the family's draws**: right after $\mu$, which is drawn only for a
protected writer.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/draws.rs::draw_parameters` -/
def muPrimeIndex (protects : Bool) (tau bounds mirror : ℕ) :
    Fin (groupDrawCount (portedGroups protects tau bounds mirror)) :=
  ⟨protects.toNat, by
    simp only [groupDrawCount, portedGroups, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, Ledger.GroupKind.len]
    omega⟩

/-- **The write member with the residual term.** The summand gains $\mu'$ times the increment
summand. The target gains $\mu'$ times the residual. The terminal adds $\mu'$ times the
increment terminal.

Read `write` as the write member without the residual, `increment` as the summand
$\sum_\pi W_\pi\,\omega_{{\rm Out},\pi}$ with its terminal, and `residual` as $c_{\Delta,P}$.
The outputs stay those of `write`.

`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::PortFamily::write`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/members.rs::member_target` -/
def residualClaim (write : HostedClaim O) (increment : HostedMember O write.shape)
    (muPrime residual : F128) : HostedClaim O where
  shape := write.shape
  member := {
    summand := fun data => write.member.summand data + C muPrime * increment.summand data
    degreeOf_summand_le := fun data round =>
      (degreeOf_add_le round _ _).trans <| max_le (write.member.degreeOf_summand_le data round)
        ((degreeOf_C_mul_le _ round _).trans (increment.degreeOf_summand_le data round))
    outputs := write.member.outputs
    expectedFinalClaim := fun view =>
      write.member.expectedFinalClaim view + muPrime * increment.expectedFinalClaim view }
  target := write.target + muPrime * residual

/-- **A ported port family**: its draw counts and its members without the residual term.

How to read it: `before` and `after` are the members before and after the write member, in
Rust's key order (`PortAccess`; then `PortBounds`, `PortOneHot`). `write` is the write member
without the term in $\mu'$, and `writeTarget` its target
$WA_P(a_{\rm ram}, b, r_5) + \mu\, WA_P(a_{\rm ram}, b, r_4)$. `increment` is the summand that
$\mu'$ multiplies, and `residual` is the claim $c_{\Delta,P}$. Both are fixed by the statement.
They do not depend on the late draws, since Rust reads them from the bridge. The increment
terminal reads the family's endpoint, like every other terminal, so it also takes the first
member index.

Each part takes the statement, the family's draws and its first member index. The shape fields
say the draws never change the shapes.

`crates/binary-jolt-verifier/src/stages/reduce/ports/members.rs::PortFamily::members`,
`batch/pipeline.rs::PortBatchInputs::new` -/
structure PortedFamily (O : OracleBundle) (S : Type) where
  /-- Whether the family is a protected writer, so draws $\mu$. -/
  protects : Bool
  /-- The number of record bits, the length of $\tau_P$. -/
  tau : ℕ
  /-- The number of ports, one $\eta_\pi$ each. -/
  bounds : ℕ
  /-- The number of mirror draws. -/
  mirror : ℕ
  /-- The number of trailing host coordinates in the family's packet point. -/
  pointBits : ℕ
  /-- The shapes of the members before the write member. -/
  beforeShapes : List MemberShape
  /-- The members before the write member. -/
  before : S → (Fin (groupDrawCount (portedGroups protects tau bounds mirror)) → F128) → ℕ →
    List (HostedClaim O)
  /-- The members before the write member have the listed shapes. -/
  before_shapes : ∀ statement slice first, claimShapes (before statement slice first) = beforeShapes
  /-- The shape of the write member. -/
  writeShape : MemberShape
  /-- The write member without the residual term. -/
  write : S → (Fin (groupDrawCount (portedGroups protects tau bounds mirror)) → F128) → ℕ →
    HostedMember O writeShape
  /-- The target of the write member without the residual term. -/
  writeTarget : S → (Fin (groupDrawCount (portedGroups protects tau bounds mirror)) → F128) → F128
  /-- The summand that $\mu'$ multiplies. It depends on the statement only. -/
  incrementSummand : S → O.Data → MvPolynomial (Fin writeShape.windowLength) F128
  /-- The increment summand with its terminal, which reads the endpoint at the first member. -/
  increment : S → ℕ → HostedMember O writeShape
  /-- The increment member's summand is `incrementSummand`, whatever the first member index. -/
  increment_summand : ∀ statement first,
    (increment statement first).summand = incrementSummand statement
  /-- The increment claim $c_{\Delta,P}$ that the bridge sent. -/
  residual : S → F128
  /-- The shapes of the members after the write member. -/
  afterShapes : List MemberShape
  /-- The members after the write member. -/
  after : S → (Fin (groupDrawCount (portedGroups protects tau bounds mirror)) → F128) → ℕ →
    List (HostedClaim O)
  /-- The members after the write member have the listed shapes. -/
  after_shapes : ∀ statement slice first, claimShapes (after statement slice first) = afterShapes

namespace PortedFamily

variable (family : PortedFamily O S)

/-- The family's challenge groups. -/
abbrev groups : List Ledger.GroupKind :=
  portedGroups family.protects family.tau family.bounds family.mirror

/-- The place of $\mu'$ in the family's draws. -/
abbrev muPrime : Fin (groupDrawCount family.groups) :=
  muPrimeIndex family.protects family.tau family.bounds family.mirror

/-- **The draws without $\mu'$**: the family's draws with $\mu'$ set to zero. Every part except
the residual term reads these, so no such part depends on $\mu'$. -/
def clear (slice : Fin (groupDrawCount family.groups) → F128) :
    Fin (groupDrawCount family.groups) → F128 :=
  Function.update slice family.muPrime 0

/-- **The write member of the family**: the write member, plus $\mu'$ times the increment
summand, with target plus $\mu'$ times $c_{\Delta,P}$.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/members.rs::member_target`, `:177-180` -/
def writeClaim (statement : S) (slice : Fin (groupDrawCount family.groups) → F128) (first : ℕ) :
    HostedClaim O :=
  residualClaim ⟨family.writeShape, family.write statement (family.clear slice) first,
      family.writeTarget statement (family.clear slice)⟩
    (family.increment statement first) (slice family.muPrime) (family.residual statement)

/-- **The hosted claims of the family** in Rust's member order: the members before the write
member, the write member with its residual term, then the members after it.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/members.rs::member_targets` -/
def claims (statement : S) (slice : Fin (groupDrawCount family.groups) → F128) (first : ℕ) :
    List (HostedClaim O) :=
  family.before statement (family.clear slice) first ++
    family.writeClaim statement slice first :: family.after statement (family.clear slice) first

/-- The family's claims have the fixed shapes. -/
theorem claims_shapes (statement : S) (slice : Fin (groupDrawCount family.groups) → F128)
    (first : ℕ) :
    claimShapes (family.claims statement slice first) =
      family.beforeShapes ++ family.writeShape :: family.afterShapes := by
  simp only [claims, claimShapes, List.map_append, List.map_cons] at *
  rw [← claimShapes, ← claimShapes, family.before_shapes, family.after_shapes]
  rfl

/-- **The port-family contract of a ported family.** Its groups are `portedGroups`. Its claims
are `PortedFamily.claims`, whose write member checks the residual $c_{\Delta,P}$.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/draws.rs::draw_parameters`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/members.rs::family_members` -/
def contract : PortFamilyContract O S where
  parameterGroups := family.groups
  shapes := family.beforeShapes ++ family.writeShape :: family.afterShapes
  pointBits := family.pointBits
  claims := family.claims
  claims_shapes := family.claims_shapes

end PortedFamily

end BinaryJoltQed.Piop.Reduce.Ports.Ported
