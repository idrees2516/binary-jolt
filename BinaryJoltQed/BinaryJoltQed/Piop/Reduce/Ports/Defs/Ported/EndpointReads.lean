import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.EndpointPlan

/-!
# The reads of the endpoint keys of a ported family

Each key of the endpoint plan names one read. This file gives each read as Rust stores it: a
linear part over the committed columns, which the first member sends, and a public constant,
which each reader adds back.

A pointer read is a `DigitRead` of one digit: its weight on each digit value. Its linear part
is linear in the digit's committed indicator columns. The tables below take those columns as
an argument, so they describe general committed data, not only encoded pointers. The padding
read is a sum of digit reads, one per base digit, weighed by the padding draws. A word form and
a flag are committed columns, with constant zero.

## Main definitions

* `PortedPoints.placePoint`, `CycleEndpoint.place`: the point of each cycle endpoint.
* `headWeight`, `carryWeight`, `addressWord`: the weight of a head, carry or address read on
  one digit value.
* `PortedLayouts.keyDigitRead`: the digit that a key reads, and its weights.
* `wordForms`, `sentFlags`: the word forms and the sent flags, in Rust's order.
* `PortedLayouts.keyLinear`, `PortedLayouts.keyConstant`: a key's linear part and constant.
* `PortedLayouts.digitValue`: a digit key's read on committed columns, linear part plus
  constant.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript

/-- **The point of a cycle endpoint**: $r_4$, $r_5$, or the link point $r_3$. -/
def PortedPoints.placePoint (points : PortedPoints) : CyclePlace → ℕ → F128
  | .read => points.cycle .read
  | .value => points.cycle .value
  | .link => points.link

/-- The cycle place of a member's cycle endpoint. -/
def CycleEndpoint.place : CycleEndpoint → CyclePlace
  | .read => .read
  | .value => .value

/-- **The weight of a head entry on digit value `v`**: with $s = v + \ell_u + c_{\rm in}$, it
is $\mathrm{eq}(a_u, s \bmod 2^w)$ when $s$ carries `carryOut`, and zero otherwise. It is
`headEntry` with the base's digit replaced by `v`.

`crates/binary-jolt-verifier/src/stages/link/pointer/shifted.rs::PointerFactorPlan::new` -/
def headWeight (widths : List ℕ) (lanes : ℕ) (address : ℕ → F128) (lane u : ℕ)
    (carryIn carryOut : Bool) (v : ℕ) : F128 :=
  let sum := v + laneDigit widths lanes lane u + carryIn.toNat
  if sum / 2 ^ digitWidth widths u = carryOut.toNat then
    digitWeight address (digitStart widths u) (digitWidth widths u) (sum % 2 ^ digitWidth widths u)
  else 0

/-- **The weight of a carry read on digit value `v`**: the generate read $[v + a \ge 2^w]$ or the
propagate read $[v + a = 2^w - 1]$. It is `carryRead` with the base's digit replaced by `v`.

`crates/binary-jolt-verifier/src/stages/link/pointer/scalar.rs::ScalarPlan::bind` -/
def carryWeight (widths : List ℕ) (u addend : ℕ) (generate : Bool) (v : ℕ) : F128 :=
  let digit := v + addend
  if generate then (if 2 ^ digitWidth widths u ≤ digit then 1 else 0)
  else if digit + 1 = 2 ^ digitWidth widths u then 1 else 0

/-- **The byte-address word of digit value `v`**: the digit of $v + o_u + c$ placed at its byte
position, for the RAM's word origin `origin` and incoming carry $c$. With `delta`, it is the
exclusive or of the words with and without the carry.

How to read it. A word index becomes a byte address by three low zero bits, so digit `u` starts
at bit $3 + s_u$. `origin` is the RAM's lowest address divided by eight.

`crates/binary-jolt-verifier/src/stages/link/pointer/scalar.rs::address_word`,
`crates/binary-jolt-verifier/src/stages/link/pointer/scalar.rs::ScalarPlan::byte_address` -/
def addressWord (widths : List ℕ) (origin u : ℕ) (delta : Bool) (v : ℕ) : ℕ :=
  let bits (carry : ℕ) :=
    (v + digitOf widths origin u + carry) % 2 ^ digitWidth widths u * 2 ^ (3 + digitStart widths u)
  if delta then bits 1 ^^^ bits 0 else bits 0

/-- **The weight of the base's padding read on digit value `v`**: $1 + e(0)$, one on a nonzero
value and zero on zero.

`crates/binary-jolt-verifier/src/stages/link/pointer.rs::AuxRead::add_padding` -/
def paddingWeight (v : ℕ) : F128 :=
  if v = 0 then 0 else 1

namespace PortedLayouts

variable {ports : ℕ} (layouts : PortedLayouts ports)

/-- The digit widths of a pointer: the cycle pointer, or the base of a port. -/
def pointerWidths : PointerOf → List ℕ
  | .cycle => layouts.cycleWidths
  | .base π => if h : π < ports then layouts.baseWidths ⟨π, h⟩ else []

/-- **A read of digit `u` of a pointer**, by its weight on each digit value. Both pointers of a
ported family are affine. -/
def digitReadOf (pointer : PointerOf) (u : ℕ) (weight : ℕ → F128) : DigitRead :=
  ⟨2 ^ digitWidth (layouts.pointerWidths pointer) u, true, weight⟩

/-- **The digit that a key reads, and its weights**, at lane `lane`. A word form, a flag, a
padding read and a key whose port is outside the layouts read no single digit.

How to read it. `origin` is the RAM's word origin, for the byte-address reads. The weights are
those of `Layouts.lean`, as functions of the digit value.

The digit index is not checked. A cycle or base index past the last digit still gets a read.
That digit has width zero, so its only value is zero, and its weight there can be one. The
result reads a real digit only for an index inside the layout. The geometry's columns take
such indices, and the plan's candidates take cycle indices below `cycleWidths.length`.

`crates/binary-jolt-verifier/src/stages/reduce/ports/reads.rs::PortReads::read` -/
def keyDigitRead (points : PortedPoints) (origin lane : ℕ) :
    EndpointKey → Option (PointerOf × ℕ × DigitRead)
  | .cycle place u => some (.cycle, u, layouts.digitReadOf .cycle u fun v =>
      digitWeight (points.placePoint place) (digitStart layouts.cycleWidths u)
        (digitWidth layouts.cycleWidths u) v)
  | .head π u cin cout => if h : π < ports then
      some (.base π, u, layouts.digitReadOf (.base π) u
        (headWeight (layouts.baseWidths ⟨π, h⟩) (layouts.portLaneBits ⟨π, h⟩) points.address
          lane u cin cout))
    else none
  | .carry π u generate addend => if h : π < ports then
      some (.base π, u, layouts.digitReadOf (.base π) u
        (carryWeight (layouts.baseWidths ⟨π, h⟩) u addend generate))
    else none
  | .address π u delta => if h : π < ports then
      some (.base π, u, layouts.digitReadOf (.base π) u fun v =>
        Protocol.lift
          (BitVec.ofNat 64 (addressWord (layouts.baseWidths ⟨π, h⟩) origin u delta v)) points.bit)
    else none
  | .direct π u => if h : π < ports then
      some (.base π, u, layouts.digitReadOf (.base π) u fun v =>
        digitWeight points.address (digitStart (layouts.baseWidths ⟨π, h⟩) u)
          (digitWidth (layouts.baseWidths ⟨π, h⟩) u) v)
    else none
  | .mirror π u => if h : π < ports then
      some (.base π, u, layouts.digitReadOf (.base π) u fun v =>
        mirroredWeight points.address (digitStart (layouts.baseWidths ⟨π, h⟩) u)
          (digitWidth (layouts.baseWidths ⟨π, h⟩) u) v)
    else none
  | .word _ | .flag _ | .padding _ => none

end PortedLayouts

/-- **The word forms of a family, first use first**: the pairs (port, words) over the used and
routed ports of each flavour, flavours in flag order. Flavours that share a port and a word count
share the form.

How to read it. `routes f π` says port `π` of flavour `f` has an output view. Only such a port
stores an increment, so only it has a word form. A read-only port adds no form, even with words.

Why both filters. Rust walks the used ports (words above zero) of each active flavour. Each
port's increment forms are empty unless its increment is stored, which happens exactly when the
port has an output view.

`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::word_functionals`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/direction.rs::FamilyLowering::active`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/direction.rs::PortLowering::new`,
`direction.rs::PortLowering::increment_forms` -/
def wordForms {flavours ports : ℕ} (words : Fin flavours → Fin ports → ℕ)
    (routes : Fin flavours → Fin ports → Bool) : List (ℕ × ℕ) :=
  ((List.finRange flavours).flatMap fun f =>
    ((List.finRange ports).filter fun π => decide (0 < words f π) && routes f π).map
      fun π => (π.val, words f π)).eraseDups

/-- **The flavours whose flag is sent**: the active flavours with a flag selector, in flag
order. A flavour is active when some port has words.

`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::grouped` -/
def sentFlags {recordBits flavours ports : ℕ} (source : Fin flavours → SelectorSource recordBits)
    (words : Fin flavours → Fin ports → ℕ) : List ℕ :=
  ((List.finRange flavours).filter fun f =>
    (match source f with | .flag => true | .tile _ => false) &&
      (List.finRange ports).any fun π => 0 < words f π).map (·.val)

namespace PortedLayouts

variable {O : OracleBundle} {laneBits recordBits flavours ports : ℕ}
  (layouts : PortedLayouts ports)

/-- **The linear part of a key's read** on the lane-and-record grid: what the first member sends
for the key's group.

How to read it. `indicator p u g v` is the committed indicator column of value `v` of digit `u`
of pointer `p`, on record `g`. A digit read is the linear part of its `DigitRead` on those
columns. The padding read sums its digits' linear parts, weighed by the padding draws among
`draws`. A word form is its masked increment and a flag its selector column. `routes` says
which ports have an output view, and so a word form.

`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::PortFamily::endpoint` -/
def keyLinear (points : PortedPoints) (origin : ℕ) (words : Fin flavours → Fin ports → ℕ)
    (routes : Fin flavours → Fin ports → Bool) (selector : Fin flavours → Vertex recordBits → F128)
    (increment : Fin ports → Vertex laneBits → Vertex recordBits → F128)
    (indicator : PointerOf → ℕ → Vertex recordBits → ℕ → F128)
    (draws : Fin layouts.mirrorDraws → F128) :
    EndpointKey → Vertex laneBits → Vertex recordBits → F128
  | .word w => match (wordForms words routes)[w]? with
    | some (π, n) => if h : π < ports then laneMask n (increment ⟨π, h⟩) else fun _ _ => 0
    | none => fun _ _ => 0
  | .flag f => fun _ g => if h : f < flavours then selector ⟨f, h⟩ g else 0
  | .padding π => fun _ g => if h : π < ports then
      ∑ u, draws (layouts.paddingSlotOf ⟨π, h⟩ u) *
        (layouts.digitReadOf (.base π) u paddingWeight).linearPart (indicator (.base π) u g)
    else 0
  | key => fun lane g => match layouts.keyDigitRead points origin (vertexIndex lane) key with
    | some (p, u, read) => read.linearPart (indicator p u g)
    | none => 0

/-- **The public constant of a key's read** at each lane: its digit read's constant, and zero
for a word form, a flag or a padding read. On an affine layout the padding constant cancels.

`crates/binary-jolt-verifier/src/stages/reduce/ports/reads.rs::PortReads::constant` -/
def keyConstant (points : PortedPoints) (origin : ℕ) (key : EndpointKey)
    (lane : Vertex laneBits) : F128 :=
  match layouts.keyDigitRead points origin (vertexIndex lane) key with
  | some (_, _, read) => read.constant
  | none => 0

/-- **The value of a digit key's read on committed indicator columns**: its `DigitRead`'s
linear part plus its constant. A word form, a flag or a padding read reads no single digit, and
gives zero here.

How to read it. `lane` is the lane index, which only a head entry reads. `indicator p u g v`
is the committed column of value `v` of digit `u` of pointer `p`, on record `g`. The columns
need not be one-hot. `PortedGeometry.ofLayouts` takes its summand columns from this value. So
the members' summands and the sent fields use the same affine functionals.

`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::segment_reads_with`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/claims.rs::tensor_claims_with` -/
def digitValue (points : PortedPoints) (origin lane : ℕ)
    (indicator : PointerOf → ℕ → Vertex recordBits → ℕ → F128) (key : EndpointKey)
    (g : Vertex recordBits) : F128 :=
  match layouts.keyDigitRead points origin lane key with
  | some (p, u, read) => read.value (indicator p u g)
  | none => 0

end PortedLayouts

end BinaryJoltQed.Piop.Reduce.Ports.Ported
