import BinaryJoltQed.Piop.Bigint.Defs.CycleMember

/-!
# The draws behind the Xbigint membership gathers

The membership gathers say that every live record of a class names a trace row whose `Advice`
bit is one and whose `Imm` word is the class code. Two draws turn that statement into the
router's sum.

First Rust draws a registration point $\tau$ per class. The class's two membership sums at
$\tau$ hold for every $\tau$ when the membership holds. When it fails, they hold for few $\tau$.

Then, after the RAM endpoint coefficients, Rust draws $\gamma_A$ and $\gamma_I$ per class, in
class order. The router's sum closes at those coefficients when every class's sums close. When
one does not, it closes for few coefficients.

`Proofs/PhaseDraws.lean` gives both draws a certificate, in Rust's draw shape.

## Main definitions

* `ClassRecords.immWord`: the packed `Imm` word of a trace row.
* `ClassRecords.MembershipHolds`: every live record names a row of the class.
* `ClassRecords.adviceTrace`, `ClassRecords.immTrace`: the trace sides of the two sums.
* `ClassRecords.SumsClose`, `ClassRecords.defects`: both membership sums close at a
  registration point, and by how much they miss.
* `drawnClasses`: the classes with their drawn registration points and coefficients.
* `MembershipGathersClose`: the router's sum closes at the drawn coefficients.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Bigint

open Interactive Verifier.Transcript
open Integer.Bridge (rawField)
open VirtualOperands (Weight pair)

namespace ClassRecords

variable {O : OracleBundle} (c : ClassRecords O)

/-- **The packed `Imm` word of a trace row**: $\sum_{b < 64} X^b\, S(\mathit{cycle}, b)$.

How to read it: `rawField (2 ^ b)` is the field element $X^b$. -/
def immWord (imm : Weight F128) (cycle : ℕ) : F128 :=
  ∑ bit ∈ Finset.range 64, rawField (2 ^ bit) * imm cycle bit

/-- **The membership relation of a class**: every live record names a trace row whose `Advice`
bit is one and whose `Imm` word is the class code.

How to read it: `advice` and `imm` are the two source tables on the trace.
`crates/binary-jolt-verifier/src/bitz/bridge/classes.rs::membership_weights` -/
def MembershipHolds (advice imm : Weight F128) : Prop :=
  ∀ record < c.reduction.live,
    advice (c.pointer record) 0 = 1 ∧ immWord imm (c.pointer record) = c.code

/-- **The trace side of the `Advice` sum** at $\tau$: the registered `Advice` weight pushed to
the cycles and paired with the `Advice` table. -/
def adviceTrace (logT : ℕ) (advice : Weight F128) (tau : Fin c.reduction.logRecords → F128) :
    F128 :=
  pair logT (c.table.push (c.reduction.adviceGatherWeight tau)) advice

/-- **The trace side of the `Imm` sum** at $\tau$: the registered `Imm` weight pushed to the
cycles and paired with the `Imm` table. -/
def immTrace (logT : ℕ) (imm : Weight F128) (tau : Fin c.reduction.logRecords → F128) : F128 :=
  pair logT (c.table.push (c.reduction.immGatherWeight tau)) imm

/-- **Both membership sums of a class close at $\tau$**: the `Advice` side is the live mass
$\ell(\tau)$, and the `Imm` side is $c\, \ell(\tau)$.

How to read it: these are the two claims that `register` pushes for the class.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
def SumsClose (logT : ℕ) (advice imm : Weight F128) (tau : Fin c.reduction.logRecords → F128) :
    Prop :=
  c.adviceTrace logT advice tau = c.reduction.registrationMass tau ∧
    c.immTrace logT imm tau = c.code * c.reduction.registrationMass tau

/-- **The two defects of a class at $\tau$**: each trace side minus its claimed value, first
`Advice`, then `Imm`. Both are zero exactly when the sums close. -/
def defects (logT : ℕ) (advice imm : Weight F128) (tau : Fin c.reduction.logRecords → F128) :
    Fin 2 → F128 :=
  ![c.adviceTrace logT advice tau - c.reduction.registrationMass tau,
    c.immTrace logT imm tau - c.code * c.reduction.registrationMass tau]

end ClassRecords

variable {O : OracleBundle}

/-- **The classes with their draws**: class $j$ gets the registration point $\tau_j$ and the
coefficients $\gamma_{A,j} = \gamma_j(0)$ and $\gamma_{I,j} = \gamma_j(1)$.

How to read it: `gammas` is indexed by class, then by source, in Rust's draw order.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
def drawnClasses {n : ℕ} (classes : Fin n → ClassRecords O)
    (taus : ∀ j, Fin (classes j).reduction.logRecords → F128) (gammas : Fin n → Fin 2 → F128) :
    List (MemberClass O) :=
  List.ofFn fun j => { toClassRecords := classes j, gather := ⟨taus j, gammas j 0, gammas j 1⟩ }

/-- **The router's sum closes at the drawn coefficients**: the residuals of the two membership
gathers sum with `other` to zero.

How to read it: `other` is the residual of the rest of the router. It is fixed before the
draw of the coefficients. `advice` and `imm` are the source tables on the trace.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
def MembershipGathersClose {n : ℕ} (logT : ℕ) (classes : Fin n → ClassRecords O)
    (taus : ∀ j, Fin (classes j).reduction.logRecords → F128) (advice imm : O.Data → Weight F128)
    (data : O.Data) (other : F128) (gammas : Fin n → Fin 2 → F128) : Prop :=
  (adviceGather (drawnClasses classes taus gammas) advice).residual logT data +
      (immGather (drawnClasses classes taus gammas) imm).residual logT data + other = 0

end BinaryJoltQed.Piop.Bigint
