import BinaryJoltQed.Ext.Bigint.Index
import BinaryJoltQed.Piop.Integer.Records.Defs.Class

/-!
# The integer classes of the ten Xbigint instructions

Each Xbigint instruction has an integer class, as each M opcode does. A record of the class holds
five numbers: the operands $A$ and $B$, the result $C$, a slack $S$ and a quotient $Q$. `INVMOD`
has no $A$. The class asks two rank-one equations of the record, over $\mathbb{Z}$:

* `MULMOD`: $A \cdot B = Q p + C$, and `INVMOD`: $C \cdot B = Q p + 1$;
* both: $0 \cdot 1 = C + S - (p - 1)$, so $C \le p - 1$.

Here $p$ is the modulus of the instruction. The equations use the linear forms of the M classes
(`Piop/Integer/Records/Defs/Class.lean`). This file transcribes Rust's classes
(`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::new`).

## Main definitions

* `ViewKind`, `RecordValues`: the five views of a record and their values.
* `portKinds`, `viewKinds`, `slackBits`, `quotientBits`, `viewWidth`, `viewOffset`,
  `logicalBits`: the layout of a record.
* `limbForm`, `scaleByConstant`, `viewForm`: the linear forms of the class.
* `mainEquation`, `guardEquation`, `equations`: the two equations.
* `viewValues`, `Fits`, `reduceToWidths`, `EquationsHold`: what the class asks of a record.
* `bitCoefficient`, `formConstant`: the equations as the integer argument reads them.
* `compute`, `operands`, `honestQuotient`: the mathematical result and quotient.
* `OperandsFit`, `packedA`, `encode`, `dummyRecord`: the records that Rust's prover writes.

## Main statements

This file states no theorems. The statements are in `Piop/Bigint/Proofs/Class.lean`.
-/

namespace BinaryJoltQed.Piop.Bigint

open Ext.Bigint (Call Modulus)
open Integer (FormSide)
open Integer.Records (LinearForm FormTerm RankOneEquation)

/-! ## The layout of a record -/

/-- The bit width of each port: four 64-bit words, so 256 bits.
`crates/binary-jolt-arith/src/integer/bigint.rs::WIDTH` -/
def portWidth : ℕ := 256

/-- The five views of an Xbigint record. `A`, `B` and `C` come from RAM ports. The slack and the
quotient are advice that the prover commits.
`crates/binary-jolt-arith/src/integer/bigint.rs::WideViewKind` -/
inductive ViewKind
  /-- The first operand of `MULMOD`. -/
  | a
  /-- The second operand of `MULMOD`, or the operand of `INVMOD`. -/
  | b
  /-- The result. -/
  | c
  /-- The slack $S = p - 1 - C$. -/
  | slack
  /-- The quotient $Q$ of the main equation. -/
  | quotient
  deriving DecidableEq, Repr

/-- **The values of the five views of a record**, as natural numbers. `INVMOD` has no `A` view,
so its records ignore `a`. -/
structure RecordValues where
  /-- The operand $A$. -/
  a : ℕ
  /-- The operand $B$. -/
  b : ℕ
  /-- The result $C$. -/
  c : ℕ
  /-- The slack $S$. -/
  slack : ℕ
  /-- The quotient $Q$. -/
  quotient : ℕ
  deriving DecidableEq, Repr

/-- The value of one view of a record. -/
def RecordValues.get (r : RecordValues) : ViewKind → ℕ
  | .a => r.a
  | .b => r.b
  | .c => r.c
  | .slack => r.slack
  | .quotient => r.quotient

/-- The modulus $p$ of an instruction, as a number. -/
def modulus (call : Call) : ℕ := call.modulus.value

/-- The RAM views of an instruction, in logical order. `INVMOD` omits `A`.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::new` (`ports`) -/
def portKinds : Call → List ViewKind
  | .mulmod _ => [.a, .b, .c]
  | .invmod _ => [.b, .c]

/-- All views of an instruction, in logical order: the RAM views, then the slack and the
quotient. `crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::new` (`views`) -/
def viewKinds (call : Call) : List ViewKind :=
  portKinds call ++ [.slack, .quotient]

/-- **The number of logical bits of a record**: $5 \cdot 256 + 1 = 1281$ for `MULMOD` and
$4 \cdot 256 = 1024$ for `INVMOD`. `MULMOD` keeps $2 \cdot 256 + 1$ advice bits for every
modulus. `crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::logical_bits_for` -/
def logicalBits : Call → ℕ
  | .mulmod _ => 5 * portWidth + 1
  | .invmod _ => 4 * portWidth

/-- **The bit width of the slack.** For `MULMOD` it is the bit width of $p - 1$, the largest
result. For `INVMOD` it is the port width.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::new` (`slack`) -/
def slackBits : Call → ℕ
  | .mulmod m => Nat.size (m.value - 1)
  | .invmod _ => portWidth

/-- **The bit width of the quotient**: the logical bits left after the RAM views and the slack.
Read `-` as truncated subtraction of natural numbers. It never truncates here.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::new` (`quotient`) -/
def quotientBits (call : Call) : ℕ :=
  logicalBits call - (portKinds call).length * portWidth - slackBits call

/-- The bit width of each view: the port width for `A`, `B` and `C`.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::new` (`views`) -/
def viewWidth (call : Call) : ViewKind → ℕ
  | .a | .b | .c => portWidth
  | .slack => slackBits call
  | .quotient => quotientBits call

/-- The position of a view in the logical order. It is the length of the list for a view the
class lacks, such as `A` of `INVMOD`. -/
def viewIndex (call : Call) (kind : ViewKind) : ℕ :=
  (viewKinds call).idxOf kind

/-- **The logical offset of the view at position `view`**: the sum of the widths of the views
before it. `crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::new` (`offset`) -/
def viewOffset (call : Call) (view : ℕ) : ℕ :=
  (((viewKinds call).take view).map (viewWidth call)).sum

/-! ## The linear forms -/

/-- **The value of a view of width `width` as a form**: a sum of slices of at most 64 bits.
Read the term at position $j$ as bits $64j$ to $64j + 63$ of view `view`, shifted left by $64j$.
The last slice is shorter when 64 does not divide the width.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::new` (`form`) -/
def limbForm (view width : ℕ) : LinearForm :=
  ⟨(List.range ((width + 63) / 64)).map fun j =>
    ⟨1, 64 * j, .slice view (64 * j) (min 64 (width - 64 * j))⟩⟩

/-- The sum of a list of forms: their terms concatenated. -/
def formSum (forms : List LinearForm) : LinearForm :=
  forms.foldr (· + ·) 0

/-- A form with every scale multiplied by `s` and every shift increased by `h`. Its value is the
form's value times $s \cdot 2^h$. -/
def scaleTerms (form : LinearForm) (s : ℤ) (h : ℕ) : LinearForm :=
  ⟨form.terms.map fun term => { term with scale := term.scale * s, shift := term.shift + h }⟩

/-- **A form times a constant `n` below $2^{256}$.** Rust writes `n` in eight base-$2^{32}$
digits, least significant first. Each nonzero digit $d_i$ adds a copy of the form scaled by
$d_i \cdot 2^{32 i}$. A constant at or above $2^{256}$ loses its high digits.
`crates/binary-jolt-arith/src/integer/form.rs::LinearForm::scale_unit_terms`,
`crates/binary-jolt-arith/src/integer/bigint.rs::digits` -/
def scaleByConstant (form : LinearForm) (n : ℕ) : LinearForm :=
  formSum <| (List.range 8).map fun i =>
    let digit : ℕ := n / 2 ^ (32 * i) % 2 ^ 32
    if digit = 0 then 0 else scaleTerms form digit (32 * i)

/-- **The form of a view of an instruction**: its value, read from its position and width.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::new` (`form`) -/
def viewForm (call : Call) (kind : ViewKind) : LinearForm :=
  limbForm (viewIndex call kind) (viewWidth call kind)

/-- The constant form one. -/
def oneForm : LinearForm := LinearForm.constant 1 0

/-! ## The equations -/

/-- **The main equation of an instruction.** For `MULMOD` it reads $A \cdot B = Q p + C$. For
`INVMOD` it reads $C \cdot B = Q p + 1$. The quotient form is scaled by the digits of $p$.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::new` (`main`) -/
def mainEquation (call : Call) : RankOneEquation :=
  match call with
  | .mulmod m =>
      ⟨viewForm call .a, viewForm call .b,
        scaleByConstant (viewForm call .quotient) m.value + viewForm call .c⟩
  | .invmod m =>
      ⟨viewForm call .c, viewForm call .b,
        scaleByConstant (viewForm call .quotient) m.value + oneForm⟩

/-- **The guard equation**: $0 \cdot 1 = C + S - (p - 1)$. With $S \ge 0$ it forces
$C \le p - 1$, so the result is the canonical residue. The constant $p - 1$ is written in the
digits of $p - 1$.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::new` (`guard`) -/
def guardEquation (call : Call) : RankOneEquation :=
  ⟨0, oneForm,
    viewForm call .c + viewForm call .slack - scaleByConstant oneForm (modulus call - 1)⟩

/-- **The equations of an instruction**: the main equation, then the guard.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::equations` -/
def equations (call : Call) : List RankOneEquation :=
  [mainEquation call, guardEquation call]

/-- The global integer class number of an instruction. The thirteen M classes come first, then
the ten Xbigint classes in flavour order. The number is the same in a profile without M.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::class_id` -/
def classId (call : Call) : ℕ := 13 + call.index

/-! ## What a class asks of a record -/

/-- The value of the view at each position of a record, and zero past the last view. Linear
forms read their slices from these values. -/
def viewValues (call : Call) (r : RecordValues) (view : ℕ) : ℕ :=
  match (viewKinds call)[view]? with
  | some kind => r.get kind
  | none => 0

/-- **Every view of a record fits its width.** The integer argument commits each view in its
width, so an honest record fits. `A` of `INVMOD` is no view and is not checked. -/
def Fits (call : Call) (r : RecordValues) : Prop :=
  ∀ kind ∈ viewKinds call, r.get kind < 2 ^ viewWidth call kind

/-- **A record cut to the widths of its views.** Each view keeps its low bits, as many as its width.
The forms read only these bits, so the class cannot tell a record from its cut. `a` keeps the
port width for `INVMOD` too. -/
def reduceToWidths (call : Call) (r : RecordValues) : RecordValues :=
  ⟨r.a % 2 ^ portWidth, r.b % 2 ^ portWidth, r.c % 2 ^ portWidth,
    r.slack % 2 ^ slackBits call, r.quotient % 2 ^ quotientBits call⟩

/-- **The equations of a class hold on a record**: each equation holds over $\mathbb{Z}$, with
its forms evaluated on the record's view values.
`crates/binary-jolt-arith/src/integer/form.rs::Equation` -/
def EquationsHold (call : Call) (r : RecordValues) : Prop :=
  ∀ equation ∈ equations call,
    equation.left.eval (viewValues call r) * equation.right.eval (viewValues call r) =
      equation.output.eval (viewValues call r)

/-- The coefficient of logical bit `bit` in side `side` of equation `equation`, and zero past the
last equation. The integer argument checks the equations through these coefficients.
`crates/binary-jolt-arith/src/integer/form.rs::LinearForm::visit_bits` -/
def bitCoefficient (call : Call) (equation : ℕ) (side : FormSide) (bit : ℕ) : ℤ :=
  match (equations call)[equation]? with
  | some eq => (eq.side side).bitCoefficient (viewOffset call) bit
  | none => 0

/-- The constant of side `side` of equation `equation`, and zero past the last equation.
`crates/binary-jolt-verifier/src/bitz/piop/claims.rs::block_constant` -/
def formConstant (call : Call) (equation : ℕ) (side : FormSide) : ℤ :=
  match (equations call)[equation]? with
  | some eq => (eq.side side).constantTerm
  | none => 0

/-! ## Honest records -/

/-- **The result of an instruction on operand values $A$ and $B$**, as `Ext/Bigint` defines it.
`MULMOD` gives $A B \bmod p$. `INVMOD` gives the inverse of $B$, if there is one, and ignores
$A$. `crates/binary-jolt-arith/src/integer/bigint.rs::BigintOutputs::new` -/
def compute (call : Call) (a b : ℕ) : Option ℕ :=
  match call with
  | .mulmod m => some (Ext.Bigint.mulmod m.value a b)
  | .invmod m => Ext.Bigint.invmod m.value b

/-- **The operand values $(A, B)$ of a record**, read from memory. `MULMOD` reads $A$ at `x10`
and $B$ at `x11`. `INVMOD` reads $B$ at `x10` and sets $A$ to zero, as Rust's packer does.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::pack_outputs` -/
def operands (call : Call) (regs : Rv64i.Reg → Rv64i.Word) (mem : Ext.Mem) : ℕ × ℕ :=
  match call with
  | .mulmod _ => (Ext.Bigint.operand regs mem 10, Ext.Bigint.operand regs mem 11)
  | .invmod _ => (0, Ext.Bigint.operand regs mem 10)

/-- **The honest quotient**: $\lfloor A B / p \rfloor$ for `MULMOD` and $\lfloor C B / p \rfloor$
for `INVMOD`. Rust computes both with the same division.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintOutputs::of_operands` -/
def honestQuotient (call : Call) (a b c : ℕ) : ℕ :=
  match call with
  | .mulmod m => a * b / m.value
  | .invmod m => c * b / m.value

/-- **The operands fit their ports.** Each port holds four 64-bit words. `MULMOD` checks $A$ and
$B$. `INVMOD` checks only $B$, because it has no $A$ port. Rust rejects a wider operand.
`crates/binary-jolt-arith/src/integer/bigint.rs::Operands::fit`,
`crates/binary-jolt-arith/src/integer/bigint.rs::fit_words` -/
def OperandsFit (call : Call) (a b : ℕ) : Prop :=
  match call with
  | .mulmod _ => a < 2 ^ portWidth ∧ b < 2 ^ portWidth
  | .invmod _ => b < 2 ^ portWidth

instance (call : Call) (a b : ℕ) : Decidable (OperandsFit call a b) := by
  cases call <;> unfold OperandsFit <;> infer_instance

/-- **The $A$ view that Rust packs**: the operand $A$ for `MULMOD`, and zero for `INVMOD`.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::pack_outputs` -/
def packedA (call : Call) (a : ℕ) : ℕ :=
  match call with
  | .mulmod _ => a
  | .invmod _ => 0

/-- **Rust's encoder of an honest record.** It returns the result, the slack $p - 1 - C$ and the
honest quotient. It returns `none` exactly where Rust fails: an operand does not fit its port
(`InputWidth`), or `INVMOD`'s operand has no inverse (`NonInvertible`). `compute` stays the
unchecked mathematical function.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::encode` -/
def encode (call : Call) (a b : ℕ) : Option RecordValues :=
  if OperandsFit call a b then
    (compute call (packedA call a) b).map fun c =>
      ⟨packedA call a, b, c, modulus call - 1 - c, honestQuotient call (packedA call a) b c⟩
  else none

/-- **The record of an unused slot**: the honest record of $0 \cdot 0$ for `MULMOD`, and of the
inverse of 1 for `INVMOD`. Both identities hold over the integers, so the quotient is zero.
`crates/binary-jolt-arith/src/integer/bigint.rs::BigintClass::dummy` -/
def dummyRecord (call : Call) : RecordValues :=
  match call with
  | .mulmod m => ⟨0, 0, 0, m.value - 1, 0⟩
  | .invmod m => ⟨0, 1, 1, m.value - 1 - 1, 0⟩

end BinaryJoltQed.Piop.Bigint
