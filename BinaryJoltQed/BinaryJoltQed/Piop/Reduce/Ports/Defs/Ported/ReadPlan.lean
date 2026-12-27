import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.LayoutGeometry
import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.Link.Address
import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.PointerSegments

/-!
# A family's read plan: the endpoint shape and the address plans from one source

Rust builds a family's read plan once (`ReadPlan::new`). The first member's field list reads it
(`PortFamily::grouped`), and so does the `LinkAddr` member (`plan_link_addr`). Both read the
same byte-address scalar of each port. This file states that read plan. It builds from it both
the endpoint shape and the byte-address plans of `LinkAddr`.

Each port's scalars are computed as Rust computes them (`ScalarPlan::new`). A port has one bound
scalar per distinct word count, and a byte-address scalar when it has words. A digit reads a
generate carry when its addend digit is nonzero. It reads a propagate carry when a lower addend
digit is nonzero. A byte-address digit reads its word, and its word with a carry exactly when it
reads a propagate carry.

Each digit's head entries and its direct head are computed as `PointerFactorPlan::new` computes
them, from the base's widths and the port's lane bits. The family writes exactly when a used
port has an output view, as `FamilyLowering::writes` says. The selector is one choice for the
whole family, flags or tiles, as Rust's `Selector` is. A port is padded when its base's
committed segments hold a padding block (`PointerSegments.padded`).

## Main definitions

* `ScalarDigit`, `scalarDigits`: one digit's scalar reads, and a scalar plan.
* `portWords`: the distinct word counts of a port.
* `headEntries`, `directHeadOf`: a digit's head entries, and the one that is its direct read.
* `lowersWrites`, `FamilySelector`: whether the family writes, and its family-wide selector.
* `FamilyReadPlan`: the inputs of a family's read plan that this file does not derive.
* `FamilyReadPlan.chunk`, `FamilyReadPlan.shape`: the endpoint shape it gives.
* `FamilyReadPlan.addressPlan`: the byte-address plan of a port it gives.
* `PortedPlan.ofReadPlan`, `LinkAddressReads.withReadPlan`: the plan and the member built from it.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript

/-- **The scalar reads of one digit**: its public addend digit, and which carry and address reads
it has.

`crates/binary-jolt-verifier/src/stages/link/pointer/scalar.rs::DigitReads` -/
structure ScalarDigit where
  /-- The digit's public addend digit. -/
  addend : ℕ
  /-- Whether the digit reads a generate carry. -/
  generate : Bool
  /-- Whether the digit reads a propagate carry. -/
  propagate : Bool
  /-- Whether the digit reads its byte-address word. -/
  word : Bool
  /-- Whether the digit reads its byte-address word with an incoming carry. -/
  wordDelta : Bool

/-- **A scalar plan**: the scalar reads of each digit of a pointer plus the public `addend`, as
`ScalarPlan::new` lists them.

How to read it. Digit `u`'s addend digit is digit `u` of `addend`. It generates when that is
nonzero. It propagates when a lower addend digit is nonzero, since only then can a carry reach
it. With `address`, every digit reads its byte-address word, and a propagating digit also reads
the word with a carry.

`crates/binary-jolt-verifier/src/stages/link/pointer/scalar.rs::ScalarPlan::new` -/
def scalarDigits (widths : List ℕ) (addend : ℕ) (address : Bool) : List ScalarDigit :=
  (List.range widths.length).map fun u =>
    let carry := (List.range u).any fun w => digitOf widths addend w != 0
    ⟨digitOf widths addend u, digitOf widths addend u != 0, carry, address, address && carry⟩

/-- **The distinct word counts of port `π`**, in increasing order: one bound scalar each. A
flavour that does not use the port has no words there.

`crates/binary-jolt-verifier/src/stages/reduce/ports/direction.rs::port_words` -/
def portWords {flavours ports : ℕ} (words : Fin flavours → Fin ports → ℕ) (π : Fin ports) :
    List ℕ :=
  ((((List.finRange flavours).map (words · π)).filter fun n => decide (0 < n)).mergeSort
    fun a b => decide (a ≤ b)).eraseDups

/-- **The head entries of digit `u`** of a base with digit widths `widths` and `laneBits` lane
bits, as (incoming, outgoing) carries in compile order.

How to read it. A digit varies with the lane when it starts below the lane bits. It takes an
incoming carry only when a lower digit varies. It sends an outgoing carry unless it is the top
digit, or it neither varies nor takes a carry.

`crates/binary-jolt-verifier/src/stages/link/pointer/shifted.rs::PointerFactorPlan::new`,
`crates/binary-jolt-verifier/src/stages/link/pointer/shifted.rs::PointerFactorPlan::entries` -/
def headEntries (widths : List ℕ) (laneBits u : ℕ) : List (Bool × Bool) :=
  let varies := decide (digitStart widths u < laneBits)
  let canCarry := (List.range u).any fun w => decide (digitStart widths w < laneBits)
  let top := decide (digitStart widths u + digitWidth widths u = widths.sum)
  ([false, true].filter fun i => !i || canCarry).flatMap fun i =>
    ([false, true].filter fun o => !o || !(top || (!i && !varies))).map fun o => (i, o)

/-- **The head entry that is digit `u`'s direct read**: the entry with no carry in or out, when
the digit does not vary with the lane.

`crates/binary-jolt-verifier/src/stages/link/pointer/shifted.rs::PointerFactorPlan::new` -/
def directHeadOf (widths : List ℕ) (laneBits u : ℕ) : Option (Bool × Bool) :=
  if laneBits ≤ digitStart widths u then some (false, false) else none

/-- **Whether the family's lowering writes**: some used port of a flavour has an output view.

Why the output view. Rust's lowering stores an increment exactly for a port with an output view,
and the family writes when an active port carries an increment. A straddle family's ports are
not modeled here.

`crates/binary-jolt-verifier/src/stages/reduce/ports/direction.rs::writes`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/direction.rs::PortLowering::new` -/
def lowersWrites {flavours ports : ℕ} (words : Fin flavours → Fin ports → ℕ)
    (routes : Fin flavours → Fin ports → Bool) : Bool :=
  decide (∃ f π, 0 < words f π ∧ routes f π = true)

/-- **A family's selector**: committed flags for every flavour, or a public tile for every
flavour. Rust makes this one choice for the whole family.

`crates/binary-jolt-verifier/src/stages/reduce/ports/family.rs::Selector` -/
inductive FamilySelector (recordBits flavours : ℕ) where
  /-- Every flavour's selector is its committed flag. -/
  | flags
  /-- Every flavour's selector is a public table over the records. -/
  | tiles (table : Fin flavours → Vertex recordBits → F128)

/-- The selector of each flavour under a family-wide selector. -/
def FamilySelector.source {recordBits flavours : ℕ} :
    FamilySelector recordBits flavours → Fin flavours → SelectorSource recordBits
  | .flags, _ => .flag
  | .tiles table, f => .tile (table f)

/-- Whether a family-wide selector is tiles. -/
def FamilySelector.isTiles {recordBits flavours : ℕ} : FamilySelector recordBits flavours → Bool
  | .flags => false
  | .tiles _ => true

/-- **The carry reads of one scalar digit**, as (generate, addend) pairs: the generate read
first, then the propagate read.

`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::grouped` -/
def ScalarDigit.carryReads (digit : ScalarDigit) : List (Bool × ℕ) :=
  (if digit.generate then [(true, digit.addend)] else []) ++
    (if digit.propagate then [(false, digit.addend)] else [])

/-- **The byte-address reads of one scalar digit**: `false` for the word, `true` for the word
with a carry.

`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::grouped` -/
def ScalarDigit.addressReads (digit : ScalarDigit) : List Bool :=
  (if digit.word then [false] else []) ++ (if digit.wordDelta then [true] else [])

/-- **The inputs of a family's read plan** that this file does not derive.

How to read it. `lowest` is the RAM's lowest byte address. `straddle` says it is a
straddle family. `segments π` is the committed geometry of base `π`, from which its
padding blocks follow. `linked` is the batch's class-link flag, which Rust stores in the read
plan.

`crates/binary-jolt-verifier/src/stages/reduce/ports/reads.rs::ReadPlan::new` -/
structure FamilyReadPlan (ports : ℕ) where
  /-- The RAM's lowest byte address. -/
  lowest : ℕ
  /-- Whether the family is a straddle family. -/
  straddle : Bool
  /-- The committed segments of each port's base. -/
  segments : Fin ports → PointerSegments
  /-- Whether the batch has a class link. -/
  linked : Bool

namespace FamilyReadPlan

variable {flavours ports : ℕ} (reads : FamilyReadPlan ports) (layouts : PortedLayouts ports)
  (words : Fin flavours → Fin ports → ℕ) (routes : Fin flavours → Fin ports → Bool)

/-- **Whether port `π` has a padding block**, by the family's overlap test on an affine base.

`crates/binary-jolt-verifier/src/stages/reduce/ports/family.rs::base_padding_blocks` -/
def padded (π : Fin ports) : Bool :=
  (reads.segments π).padded true

/-- **The byte-address scalar of port `π`**: the scalar of the RAM's word origin, with address
reads, when the port has words; no digits otherwise.

`crates/binary-jolt-verifier/src/stages/reduce/ports/reads.rs::ReadPlan::new`,
`crates/binary-jolt-verifier/src/stages/link/pointer/scalar.rs::ScalarPlan::byte_address` -/
def addressDigits (π : Fin ports) : List ScalarDigit :=
  if portWords words π = [] then [] else scalarDigits (layouts.baseWidths π) (reads.lowest / 8) true

/-- **The scalars of port `π`**: one bound per word count $n$, of addend $n - 1$, then the
byte address.

`crates/binary-jolt-verifier/src/stages/reduce/ports/reads.rs::PortShape::scalars`,
`crates/binary-jolt-verifier/src/stages/link/pointer/scalar.rs::ScalarPlan::bounds` -/
def scalars (π : Fin ports) : List (List ScalarDigit) :=
  (portWords words π).map (fun n => scalarDigits (layouts.baseWidths π) (n - 1) false) ++
    [reads.addressDigits layouts words π]

/-- **The reads of digit `u` of port `π`**, as `grouped` walks them.

How to read it. The carries are those of every scalar at this digit, first use first, with no
repeat. A straddle family reads no byte address. A digit needs a mirror unless its width is one.

`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::grouped`,
`crates/binary-jolt-arith/src/mirror.rs::DigitZero::needs_mirror` -/
def chunk (π : Fin ports) (u : ℕ) : ChunkShape where
  heads := headEntries (layouts.baseWidths π) (layouts.portLaneBits π) u
  carries := ((reads.scalars layouts words π).flatMap fun digits =>
    (digits[u]?).toList.flatMap ScalarDigit.carryReads).eraseDups
  addresses := if reads.straddle then [] else
    ((reads.addressDigits layouts words π)[u]?).toList.flatMap ScalarDigit.addressReads
  mirrored := digitWidth (layouts.baseWidths π) u != 1
  directHead := directHeadOf (layouts.baseWidths π) (layouts.portLaneBits π) u

/-- **The endpoint shape the read plan gives**: one chunk per digit of each base. The family
writes as its lowering says (`lowersWrites`).

`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::PortFamily::grouped` -/
def shape : EndpointShape ports where
  chunks π := (List.range (layouts.baseWidths π).length).map (reads.chunk layouts words π)
  writes := lowersWrites words routes
  straddle := reads.straddle
  padded := reads.padded

/-- **The byte-address plan of port `π`** that `LinkAddr` expands, from the same scalar.

How to read it. A digit's delta read is absent when it reads no word with a carry. It is the
constant lift of `address_word(chunk, addend, 0, true)` when `constantRead` says its linear part
is constant. Otherwise the endpoint reads it. `constantRead` is the plan's symbolic support test,
the same one `grouped` uses to skip a read.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/links.rs::address_monomials` -/
def addressPlan (constantRead : EndpointKey → Bool) (π : Fin ports) : AddressPlan where
  digits := (reads.addressDigits layouts words π).zipIdx.map fun entry =>
    ⟨entry.1.addend, entry.1.word,
      if entry.1.wordDelta then
        (if constantRead (.address π entry.2 true) then
          .constant (addressWord (layouts.baseWidths π) (reads.lowest / 8) entry.2 true 0)
        else .read)
      else .absent,
      entry.1.generate⟩
  layoutBits := (layouts.baseWidths π).sum
  lowest := reads.lowest

end FamilyReadPlan

/-- **A family's endpoint plan built from its read plan.** The shape is the read plan's. The
RAM's word origin is its lowest address divided by eight, as `ScalarPlan::byte_address` takes
it. The batch's link flag is the read plan's. Each flavour's selector comes from the family-wide
`selector`.

How to read it. `constantRead` and `aliasClass` stay inputs here.

`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::PortFamily::grouped`,
`crates/binary-jolt-verifier/src/stages/link/pointer/scalar.rs::ScalarPlan::byte_address` -/
def PortedPlan.ofReadPlan {recordBits flavours ports : ℕ} (reads : FamilyReadPlan ports)
    (layouts : PortedLayouts ports) (words : Fin flavours → Fin ports → ℕ)
    (routes : Fin flavours → Fin ports → Bool) (constantRead : EndpointKey → Bool)
    (aliasClass : EndpointKey → Option ℕ) (selector : FamilySelector recordBits flavours) :
    PortedPlan recordBits flavours ports where
  shape := reads.shape layouts words routes
  constantRead := constantRead
  aliasClass := aliasClass
  source := selector.source
  origin := reads.lowest / 8
  linked := reads.linked

/-- **A `LinkAddr` member whose address plans come from the read plan.** It keeps the router's
link point, coefficients, bit point, tile, columns, readers and target. Its terms are `terms`,
over the family's ports. Each port's address plan is the read plan's.

`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/links.rs::plan_link_addr` -/
def LinkAddressReads.withReadPlan {O : OracleBundle} {S : Type} {recordBits flavours ports : ℕ}
    (router : LinkAddressReads O S recordBits) (terms : List (Fin ports × LinkSelector))
    (reads : FamilyReadPlan ports) (layouts : PortedLayouts ports)
    (words : Fin flavours → Fin ports → ℕ) (constantRead : EndpointKey → Bool) :
    LinkAddressReads O S recordBits :=
  { router with
    ports := ports
    address := reads.addressPlan layouts words constantRead
    terms := terms }

end BinaryJoltQed.Piop.Reduce.Ports.Ported
