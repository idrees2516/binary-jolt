import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.LinkWeights
import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.EndpointPlan

/-!
# The `LinkAddr` member of a linked family

A Keccak partition or an Xbigint class ends with the late link member `LinkAddr`. This file
states it as Rust plans it, with its summand, its terminal and its round degrees. So the link
lists of both family kinds take no free member.

## What Rust does

`LinkAddr` sums, over the family's records $g$, one expression per router link term $t$:
$$\sum_g E(g) \sum_t \alpha_t\,\mathrm{sel}_t(g)\,X_{\pi_t}(g, b),$$
which must equal the router's target. Here $E(g) = \mathrm{eq}(r_{\rm link}, g)$ is the equality
column at the link's record point. $\alpha_t$ is the router's coefficient of term $t$.
$\mathrm{sel}_t$ is a committed flag or the public live tile. $X_\pi(g, b)$ is the byte address
of port $\pi$ on record $g$, lifted at the word-bit point $b$
(`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/links.rs::PortLink`).

Rust expands the byte address into monomials
(`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/links.rs::address_monomials`).
The constant high word of the lowest address comes first. Then each digit adds its plain address
read. A digit with a carry-dependent read adds one monomial per open generate start below it:
the delta read times the carry chain from that start. A digit whose delta read is constant puts
its lifted word in the coefficient instead. Each open generate start finally adds the carry
chain to the top, times the high word's carry delta.

Each monomial becomes one product of the member: the coefficient $\alpha_t$, times the lifted
word if any, times $E$, the selector and the monomial's reads
(`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/links.rs::plan_link_addr`).
The member uses no lane coordinate, so each record round has the largest product's factor count
(`crates/binary-jolt-verifier/src/stages/reduce/ports/builder.rs::Builder::finish`).

## How the Lean reads it

`LinkAddressReads` collects what the member reads: the link's terms, each port's address plan,
the statement's link point, coefficients and bit point, the tile, and the endpoint keys' columns
and readers. `LinkAddressReads.products` lists the member's products in Rust's order.

The last section states what the batch geometry must carry for the links. Rust gates the $r_3$
cycle reads of every family on the batch's class-link flag, and fixes each family's link terms
from the router's link. Neither is in the Lean geometry yet.

## Main definitions

* `AddressDigit`, `AddressPlan`, `AddressPlan.monomials`: a port's byte address and its monomials.
* `LinkAddressReads`, `LinkAddressReads.products`: the reads and products of `LinkAddr`.
* `linkAddressDegree`, `linkAddressMember`: its round degree and the member.
* `keccakAddressLinks`, `bigintAddressLinks`: the link lists with no free member.
* `RouterLink`, `batchLinksClasses`: what the geometry needs. The plan's `PortedPlan.linked`
  is `batchLinksClasses`, and `EndpointShape.places` uses it.

## Main statements

* `degreeOf_linkAddressSummand_le`: the summand fits the round degree.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript MvPolynomial
open BinaryJoltQed.Piop.Hosted (HostedMember HostView)

variable {O : OracleBundle} {S : Type}

/-! ### A port's byte address -/

/-- **The delta read of one address digit**: the read with an incoming carry.

How to read it. `absent` means the digit has no such read. `constant word` means the read is the
same on every record, the lift of `word`. `read` means the endpoint reads it.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/links.rs::address_monomials` -/
inductive AddressDelta where
  /-- The digit has no delta read. -/
  | absent
  /-- The delta read is the public lift of this word. -/
  | constant (word : ℕ)
  /-- The endpoint reads the delta read. -/
  | read
  deriving DecidableEq

/-- **One digit of a port's byte address**, as the scalar address plan lists it.

How to read it. `addend` is the digit's public addend. `word` says the digit has a plain address
read. `delta` is its delta read. `generate` says the digit has a generate carry read. A constant
delta read carries the word `address_word(chunk, addend, 0, true)`.

`crates/binary-jolt-verifier/src/stages/link/pointer/scalar.rs::DigitReads`,
`crates/binary-jolt-verifier/src/stages/link/pointer/scalar.rs::address_word` -/
structure AddressDigit where
  /-- The digit's public addend. -/
  addend : ℕ
  /-- Whether the digit has a plain address read. -/
  word : Bool
  /-- The digit's delta read. -/
  delta : AddressDelta
  /-- Whether the digit has a generate carry read. -/
  generate : Bool

/-- **One monomial of a byte address**: an optional word to lift, and the reads it multiplies.
A monomial with no lift has coefficient one. -/
structure AddressMonomial where
  /-- The word whose lift at the bit point scales the monomial, if any. -/
  lift : Option ℕ
  /-- The endpoint reads the monomial multiplies. -/
  factors : List EndpointKey

/-- **The carry chain of port `port` from digit `start` up to digit `stop`**: the generate read
of `start`, then the propagate reads above it, each with its digit's addend.

How to read it. Rust zips the digit range with `digits[start..stop]`, which is empty out of range.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/links.rs::address_monomials` -/
def carryKeys (port : ℕ) (digits : List AddressDigit) (start stop : ℕ) : List EndpointKey :=
  let window := if stop ≤ digits.length then (digits.drop start).take (stop - start) else []
  ((List.range' start (stop - start)).zip window).map fun read =>
    EndpointKey.carry port read.1 (decide (read.1 = start)) read.2.addend

/-- **The digit monomials of a byte address, from digit `chunk` on.** `generates` lists the
generate starts below `chunk`, oldest first. The result is the monomials and the final starts.

Each digit adds its plain address read. If it has a delta read, it adds one monomial per open
start, newest first: the delta read times the carry chain from that start. If it generates, it
opens a start.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/links.rs::address_monomials` -/
def digitMonomials (port : ℕ) (digits : List AddressDigit) :
    ℕ → List ℕ → List AddressDigit → List AddressMonomial × List ℕ
  | _, generates, [] => ([], generates)
  | chunk, generates, digit :: rest =>
    let plain : List AddressMonomial :=
      if digit.word then [⟨none, [.address port chunk false]⟩] else []
    let delta : List AddressMonomial :=
      match digit.delta with
      | .absent => []
      | .constant word =>
        generates.reverse.map fun start => ⟨some word, carryKeys port digits start chunk⟩
      | .read =>
        generates.reverse.map fun start =>
          ⟨none, .address port chunk true :: carryKeys port digits start chunk⟩
    let later := digitMonomials port digits (chunk + 1)
      (if digit.generate then generates ++ [chunk] else generates) rest
    (plain ++ delta ++ later.1, later.2)

/-- **The byte-address plan of one port.**

How to read it. `digits` are the port's address digits, low first. `layoutBits` is the bit count
of the port's pointer layout. `lowest` is the program's lowest RAM address.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/links.rs::address_monomials` -/
structure AddressPlan where
  /-- The port's address digits, low first. -/
  digits : List AddressDigit
  /-- The bit count of the port's pointer layout. -/
  layoutBits : ℕ
  /-- The lowest RAM address. -/
  lowest : ℕ

namespace AddressPlan

variable (plan : AddressPlan)

/-- **The span of the pointer's byte addresses**: $2^{3 + \ell}$ for a layout of $\ell$ bits,
since a word has eight bytes.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/links.rs::address_monomials` -/
def span : ℕ :=
  2 ^ (3 + plan.layoutBits)

/-- **The high word**: the lowest address with its bits below the span cleared.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/links.rs::address_monomials` -/
def high : ℕ :=
  plan.lowest / plan.span * plan.span

/-- **The high word's carry delta**: zero when the lowest address is aligned to the span, and
otherwise the bits that a carry into the high word flips.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/links.rs::address_monomials` -/
def highDelta : ℕ :=
  if plan.lowest % plan.span = 0 then 0 else (plan.high + plan.span) ^^^ plan.high

/-- **The monomials of port `port`'s byte address, after its high word.** The digit monomials
come first. Then each open generate start, newest first, adds its carry chain to the top, lifted
by the high word's carry delta.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/links.rs::address_monomials` -/
def monomials (port : ℕ) : List AddressMonomial :=
  let body := digitMonomials port plan.digits 0 [] plan.digits
  body.1 ++ body.2.reverse.map fun start =>
    ⟨some plan.highDelta, carryKeys port plan.digits start plan.digits.length⟩

end AddressPlan

/-! ### The member -/

/-- **The selector of a link term**: a committed flavour flag, or the public live tile.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/links.rs::LinkSelector` -/
inductive LinkSelector where
  /-- The committed flag of flavour `f`, in a Keccak family. -/
  | flag (f : ℕ)
  /-- The public live tile, in an Xbigint class. -/
  | live
  deriving DecidableEq

/-- **One product of `LinkAddr`**: term `term`'s coefficient, an optional lifted word, the
equality column, the term's selector and the monomial's reads.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/links.rs::plan_link_addr` -/
structure LinkProduct where
  /-- The index of the router's link term. -/
  term : ℕ
  /-- The word whose lift scales the product, if any. -/
  lift : Option ℕ
  /-- The term's selector. -/
  selector : LinkSelector
  /-- The endpoint reads of the monomial. -/
  factors : List EndpointKey

/-- **What a family's `LinkAddr` member reads.**

How to read it. `terms` are the link's terms in order: a port and a selector each. `address π` is
port `π`'s byte-address plan. `linkPoint` is the link's record point $r_{\rm link}$.
`coefficient statement t` is the router's coefficient $\alpha_t$ of term `t`. `bitPoint` is the
word-bit point $b$. `tile` is the class's public live tile. `column data key` is the record column
of an endpoint read, and `value endpoint key` its reader. `target` is the router's target.

The router drew the link and $b$ before the batch, so all of them depend on the statement only.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/links.rs::plan_link_addr` -/
structure LinkAddressReads (O : OracleBundle) (S : Type) (recordBits : ℕ) where
  /-- The number of ports of the family. -/
  ports : ℕ
  /-- The byte-address plan of each port. -/
  address : Fin ports → AddressPlan
  /-- The router link's terms, in order: a port and a selector each. -/
  terms : List (Fin ports × LinkSelector)
  /-- The link's record point $r_{\rm link}$. -/
  linkPoint : S → Fin recordBits → F128
  /-- The router's coefficient $\alpha_t$ of each term. -/
  coefficient : S → ℕ → F128
  /-- The word-bit point $b$ of six coordinates. -/
  bitPoint : S → Fin 6 → F128
  /-- The class's public live tile. -/
  tile : Vertex recordBits → F128
  /-- The record column of each endpoint read. -/
  column : O.Data → EndpointKey → Vertex recordBits → F128
  /-- The reader of each endpoint read, at the family's endpoint. -/
  value : PortedEnd → EndpointKey → F128
  /-- The router's target: Keccak's bound address share, or a class's $z_{{\rm link},c}$. -/
  target : S → F128

namespace LinkAddressReads

variable {recordBits : ℕ} (reads : LinkAddressReads O S recordBits)

/-- **The products of `LinkAddr`, in Rust's order.** Each term gives its high-word product, with
no reads, then one product per monomial of its port's byte address.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/links.rs::plan_link_addr` -/
def products : List LinkProduct :=
  reads.terms.zipIdx.flatMap fun entry =>
    let plan := reads.address entry.1.1
    ⟨entry.2, some plan.high, entry.1.2, []⟩ ::
      (plan.monomials entry.1.1).map fun monomial =>
        ⟨entry.2, monomial.lift, entry.1.2, monomial.factors⟩

/-- **The coefficient of a product**: $\alpha_t$, times the lift of its word at $b$ if it has one.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/links.rs::link_coefficient` -/
def productCoefficient (statement : S) (product : LinkProduct) : F128 :=
  match product.lift with
  | none => reads.coefficient statement product.term
  | some word =>
    reads.coefficient statement product.term *
      wordLift (reads.bitPoint statement) (BitVec.ofNat 64 word)

/-- The record column of a selector: the flag's column, or the public tile. -/
def selectorColumn (data : O.Data) : LinkSelector → MvPolynomial (Fin recordBits) F128
  | .flag f => recordColumn (reads.column data (.flag f))
  | .live => recordColumn reads.tile

/-- A selector's value at the member's point: the flag's reader, or the tile at `point`. -/
def selectorValue (endpoint : PortedEnd) (point : Fin recordBits → F128) : LinkSelector → F128
  | .flag f => reads.value endpoint (.flag f)
  | .live => eval point (recordColumn reads.tile)

/-- **One product as a polynomial** over the record coordinates. -/
def productPolynomial (statement : S) (data : O.Data) (product : LinkProduct) :
    MvPolynomial (Fin recordBits) F128 :=
  C (reads.productCoefficient statement product) *
    (equalityPolynomial (reads.linkPoint statement) * reads.selectorColumn data product.selector *
      (product.factors.map fun key => recordColumn (reads.column data key)).prod)

/-- **The summand of `LinkAddr`**: the sum of its products.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/links.rs::PortLink` -/
def summand (statement : S) (data : O.Data) : MvPolynomial (Fin recordBits) F128 :=
  (reads.products.map (reads.productPolynomial statement data)).sum

/-- **One product at the member's point**, from the endpoint's readers. -/
def productValue (statement : S) (endpoint : PortedEnd) (point : Fin recordBits → F128)
    (product : LinkProduct) : F128 :=
  reads.productCoefficient statement product *
    (eval point (equalityPolynomial (reads.linkPoint statement)) *
      reads.selectorValue endpoint point product.selector *
      (product.factors.map fun key => reads.value endpoint key).prod)

/-- **The terminal of `LinkAddr`**: the sum of its products at the member's point. The family's
first member has index `first`.

`batch/geometry.rs::FamilyPlan::index_openings` -/
def terminal (statement : S) (first : ℕ) (view : HostView recordBits 0) : F128 :=
  (reads.products.map
    (reads.productValue statement (PortedEnd.ofView first view) view.windowPoint)).sum

end LinkAddressReads

/-- **The round degree of `LinkAddr`**: the largest factor count of a product, and at least one.
A product's factors are the equality column, the selector and the monomial's reads.

`crates/binary-jolt-verifier/src/stages/link/record.rs::RecordCheck::scoped_degrees` -/
def linkAddressDegree {recordBits : ℕ} (reads : LinkAddressReads O S recordBits) : ℕ :=
  (reads.products.map fun product => product.factors.length + 2).foldr max 1

/-- A list's product of factors of degree at most one has degree at most the list's length. -/
theorem degreeOf_list_prod_le {n : ℕ} {i : Fin n} (factors : List (MvPolynomial (Fin n) F128))
    (h : ∀ p ∈ factors, p.degreeOf i ≤ 1) : factors.prod.degreeOf i ≤ factors.length := by
  induction factors with
  | nil => simp [degreeOf_one]
  | cons p rest ih =>
    have bound := degreeOf_mul_le_of (h p (by simp)) (ih fun q hq => h q (by simp [hq]))
    rw [List.prod_cons, List.length_cons]
    omega

/-- A list's sum has degree at most the largest bound of its terms, and at most one if empty. -/
theorem degreeOf_list_sum_le_foldr {α : Type} {n : ℕ} {i : Fin n} (terms : List α)
    (f : α → MvPolynomial (Fin n) F128) (bound : α → ℕ)
    (h : ∀ a ∈ terms, (f a).degreeOf i ≤ bound a) :
    (terms.map f).sum.degreeOf i ≤ (terms.map bound).foldr max 1 := by
  induction terms with
  | nil => simp [degreeOf_zero]
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, List.foldr_cons]
    exact degreeOf_add_le_of ((h a (by simp)).trans (le_max_left _ _))
      ((ih fun b hb => h b (by simp [hb])).trans (le_max_right _ _))

/-- A selector's column has degree at most one in every record bit. -/
theorem degreeOf_selectorColumn_le {recordBits : ℕ} (reads : LinkAddressReads O S recordBits)
    (data : O.Data) (selector : LinkSelector) (round : Fin recordBits) :
    (reads.selectorColumn data selector).degreeOf round ≤ 1 := by
  cases selector <;> exact degreeOf_recordColumn_le _ round

/-- **Each product of `LinkAddr` fits its factor count.** -/
theorem degreeOf_productPolynomial_le {recordBits : ℕ} (reads : LinkAddressReads O S recordBits)
    (statement : S) (data : O.Data) (product : LinkProduct) (round : Fin recordBits) :
    (reads.productPolynomial statement data product).degreeOf round ≤
      product.factors.length + 2 := by
  have factors := degreeOf_list_prod_le (i := round)
    (product.factors.map fun key => recordColumn (reads.column data key)) fun p listed => by
      obtain ⟨key, -, rfl⟩ := List.mem_map.1 listed
      exact degreeOf_recordColumn_le _ round
  rw [List.length_map] at factors
  have bound := degreeOf_mul_le_of (degreeOf_C (reads.productCoefficient statement product)
      round).le
    (degreeOf_mul_le_of (degreeOf_mul_le_of (degreeOf_equality_le (reads.linkPoint statement)
      round) (degreeOf_selectorColumn_le reads data product.selector round)) factors)
  rw [LinkAddressReads.productPolynomial]
  omega

/-- **The summand of `LinkAddr` fits its round degree.** -/
theorem degreeOf_linkAddressSummand_le {recordBits : ℕ} (reads : LinkAddressReads O S recordBits)
    (statement : S) (data : O.Data) (round : Fin recordBits) :
    (reads.summand statement data).degreeOf round ≤ linkAddressDegree reads := by
  rw [LinkAddressReads.summand, linkAddressDegree]
  exact degreeOf_list_sum_le_foldr _ _ _ fun product _ =>
    degreeOf_productPolynomial_le reads statement data product round

/-- The round degree of `LinkAddr` is positive. -/
theorem linkAddressDegree_pos {recordBits : ℕ} (reads : LinkAddressReads O S recordBits) :
    0 < linkAddressDegree reads := by
  suffices positive : ∀ degrees : List ℕ, 0 < degrees.foldr max 1 from positive _
  intro degrees
  induction degrees with
  | nil => simp
  | cons a rest ih => exact lt_of_lt_of_le ih (le_max_right _ _)

/-- **The `LinkAddr` member of a linked family.** Its window is the record coordinates, each
round of degree `linkAddressDegree`. Its target is the router's target. It sends no fields and
reads the family's endpoint at the first member index.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/links.rs::link_addr` -/
def linkAddressMember {recordBits : ℕ} (reads : LinkAddressReads O S recordBits) :
    LinkMember O S where
  windowLength := recordBits
  degrees _ := linkAddressDegree reads
  degrees_pos _ := linkAddressDegree_pos reads
  member statement first :=
    { summand := reads.summand statement
      degreeOf_summand_le := degreeOf_linkAddressSummand_le reads statement
      outputs := fun _ _ i => i.elim0
      expectedFinalClaim := reads.terminal statement first }
  target := reads.target

/-- **A Keccak partition's link members**: its `LinkAddr` member alone.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/late.rs::LateInputs::links` -/
def keccakAddressLinks {recordBits : ℕ} (reads : LinkAddressReads O S recordBits) :
    List (LinkMember O S) :=
  keccakLinks (linkAddressMember reads)

/-- **An Xbigint class's link members**: its `LinkAddr` member, then its `LinkWeights` member.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/links.rs::link_members` -/
def bigintAddressLinks {recordBits : ℕ} (address : LinkAddressReads O S recordBits)
    (weights : ClassLinkReads O S recordBits) : List (LinkMember O S) :=
  bigintClassLinks (linkAddressMember address) weights

/-! ### What the batch geometry needs for the links -/

/-- **The router's link of one family**, as far as the batch's member plan reads it.

How to read it. A Keccak partition takes a flag link. `active` lists its lowering's active
`(flavour, port)` pairs in Rust's order: active flavours by flag index, then each flavour's
ports with a positive word count. An Xbigint class takes a class link with `registers` ports.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/late.rs::link_shape`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/direction.rs::active` -/
inductive RouterLink where
  /-- A Keccak partition's flag link, over its lowering's active pairs. -/
  | flag (active : List (ℕ × ℕ))
  /-- An Xbigint class's link, over its first `registers` ports. -/
  | classLink (registers : ℕ)

namespace RouterLink

/-- **The terms a router link fixes**: a port and a selector each, in Rust's order. A flag link
takes each active pair's port under its flavour's flag. A class link takes each register's port
under the live tile.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/late.rs::link_shape` -/
def terms : RouterLink → List (ℕ × LinkSelector)
  | .flag active => active.map fun pair => (pair.2, .flag pair.1)
  | .classLink registers => (List.range registers).map fun port => (port, .live)

/-- **Whether the link adds `LinkWeights`**: only a class link does.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/late.rs::link_shape` -/
def weights : RouterLink → Bool
  | .flag _ => false
  | .classLink _ => true

end RouterLink

/-- **The batch's link-class flag**: whether any family of the batch has a class link. Each
entry is one family's router link, or `none` for a family without one.

Rust computes it as `!links.classes.is_empty()` and passes it to every family's plan. It gates
the reads at the class link cycle $r_3$ for the whole batch, not only for the classes.

`batch/geometry.rs::port_schedule_with_links_cached`,
`batch/geometry.rs::PortContribution::project` -/
def batchLinksClasses (links : List (Option RouterLink)) : Bool :=
  links.any fun link => link.any RouterLink.weights

/-- **A `LinkAddr` member follows its router link**: its terms are the link's terms, in order.

The batch geometry must carry the link to state this. Today it carries neither the lowering's
active pairs nor the class's register count.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/late.rs::schedule_links`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/links.rs::link_addr` -/
def LinkAddressReads.FollowsLink {recordBits : ℕ} (reads : LinkAddressReads O S recordBits)
    (link : RouterLink) : Prop :=
  reads.terms.map (fun term => ((term.1 : ℕ), term.2)) = link.terms

end BinaryJoltQed.Piop.Reduce.Ports.Ported
