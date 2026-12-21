import BinaryJoltQed.Piop.Sha256.Defs.Carry

/-!
# The netlist model: AND gates between GF(2)-affine maps

This module ports the netlist model of `crates/binary-jolt-sha256-gkr/src/netlist.rs`
to Lean: a gate computes `o = a · b ⊕ c` where `a`, `b` and `c` are affine forms
over the boundary bits and the wire outputs of shallower layers. A gate with an
output slot contributes a wire to its layer's bus; a gate without one is a check
gate whose value the protocol constrains to zero.

## Main definitions

* `Term`, `Form`: the summands of an affine form and the form itself.
* `Term.eval`, `Form.eval`: the value of a term and a form under an assignment.
* `Gate`, `Gate.holds`: a gate and its relation `a · b ⊕ c = 0`.
-/

namespace BinaryJoltQed.Piop.Sha256

/-- One summand of an affine form: a boundary bit or a wire of a shallower layer.
Mirrors `netlist::Term`. -/
inductive Term where
  /-- Bit `bit` of boundary word `word`. -/
  | boundary (word bit : Nat)
  /-- Wire slot `slot` of layer `layer`'s bus. -/
  | wire (layer slot : Nat)
  deriving Repr

/-- An affine form over GF(2): the XOR of some terms plus a constant flip.
Mirrors `netlist::Form`. -/
structure Form where
  /-- The form's terms. -/
  terms : List Term
  /-- The constant bit. -/
  flip : Bool
  deriving Repr

/-- The value of a term under a boundary and wire assignment. -/
def Term.eval (t : Term) (boundary : Nat → Bool) (buses : Nat → Nat → Bool) : Bool :=
  match t with
  | Term.boundary word bit => boundary (32 * word + bit)
  | Term.wire layer slot => buses layer slot

/-- The value of a form: the XOR of its terms' values plus the constant flip. -/
def Form.eval (f : Form) (boundary : Nat → Bool) (buses : Nat → Nat → Bool) : Bool :=
  f.flip.xor (f.terms.foldr (fun t acc => acc.xor (t.eval boundary buses)) false)

/-- A gate `o = a · b ⊕ c`, with an optional wire output slot. Mirrors
`netlist::Gate`; a gate with `out = none` is a check gate. -/
structure Gate where
  /-- The first multiplicand. -/
  a : Form
  /-- The second multiplicand. -/
  b : Form
  /-- The additive term. -/
  c : Form
  /-- The wire slot this gate feeds, or none for a check gate. -/
  out : Option Nat
  deriving Repr

/-- The gate's output under an assignment: `a · b ⊕ c`. -/
def Gate.output (g : Gate) (boundary : Nat → Bool) (buses : Nat → Nat → Bool) : Bool :=
  ((g.a.eval boundary buses && g.b.eval boundary buses)).xor (g.c.eval boundary buses)

/-- A check gate holds under an assignment when its output is zero. -/
def Gate.holds (g : Gate) (boundary : Nat → Bool) (buses : Nat → Nat → Bool) : Prop :=
  g.output boundary buses = false

end BinaryJoltQed.Piop.Sha256
