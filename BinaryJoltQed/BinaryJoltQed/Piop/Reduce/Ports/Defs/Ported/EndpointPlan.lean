import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.Layouts

/-!
# The endpoint plan of a ported family, as Rust groups it

The first member of a ported family sends one field per distinct linear part of its reads.
Rust computes this list in `PortFamily::grouped`. This file states that computation.

Each pointer read is linear in the committed indicator columns of one digit. On an affine
layout the zero digit has no column: its indicator is one plus the sum of the others, in
characteristic two. So a read splits into a linear part over the committed columns and a public
constant, the read's weight on the zero digit. Rust sends the linear part once per group. Each
reader adds its own constant back (`endpoint_values_for_verifier`).

A read whose linear part has empty support sends no field. Two reads of one digit share a field
when they fall in the same alias class. The alias classes and the supports are inputs here,
with the law `AliasesShareLinearParts`. The selector is a committed flag or a public tile.

## Main definitions

* `CyclePlace`, `EndpointKey`: the cycle endpoints, and the reads an endpoint carries.
* `DigitRead`: a read of one digit, with its linear part and its constant.
* `SelectorSource`: a committed flag field or a public tile.
* `ChunkShape`, `EndpointShape`, `EndpointShape.places`, `EndpointShape.candidates`: the reads
  in Rust's order.
* `EndpointGroup`, `groupCandidates`: the sent fields and their aliases.
* `readerValue`: a reader's value, the sent linear part plus the read's constant.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript

/-- **A cycle endpoint of the endpoint plan**: $r_4$, $r_5$ or the class link cycle $r_3$.

`crates/binary-jolt-verifier/src/stages/reduce/ports/family.rs::CyclePoint` -/
inductive CyclePlace where
  /-- $r_4$, the RAM read endpoint. -/
  | read
  /-- $r_5$, the value-check endpoint. -/
  | value
  /-- $r_3$, the cycle endpoint of an Xbigint class link. -/
  | link
  deriving DecidableEq

/-- **A read that the family's endpoint may carry**, keyed by plain indices.

How to read it. `word w` is the `w`-th word form in first-use order. `flag f` is the flag of
flavour `f`. `head π u cin cout` is a head entry of digit `u` of port `π`. `carry π u g a` is a
generate (`g`) or propagate read with addend digit `a`. `address π u δ` is a byte-address bit
read, with an incoming carry when `δ` holds.

`crates/binary-jolt-verifier/src/stages/reduce/ports/family.rs::Functional` -/
inductive EndpointKey where
  /-- A committed word form. -/
  | word (form : ℕ)
  /-- The committed flag of a flavour. -/
  | flag (f : ℕ)
  /-- One head entry of a base digit. -/
  | head (π u : ℕ) (carryIn carryOut : Bool)
  /-- One carry read of a base digit, shared by the bounds and the byte address. -/
  | carry (π u : ℕ) (generate : Bool) (addend : ℕ)
  /-- A byte-address bit read of a base digit, without or with an incoming carry. -/
  | address (π u : ℕ) (delta : Bool)
  /-- The direct read of a base digit. -/
  | direct (π u : ℕ)
  /-- The mirrored read of a base digit. -/
  | mirror (π u : ℕ)
  /-- A digit of the cycle pointer at a cycle endpoint. -/
  | cycle (place : CyclePlace) (u : ℕ)
  /-- The padding read of a base. -/
  | padding (π : ℕ)
  deriving DecidableEq

/-- **A read of one pointer digit**, by its weight on each digit value.

How to read it. `weight v` is the read's value on a record whose digit is `v`. `radix` is the
number of digit values. On an `affine` layout the zero value has no committed column.

`crates/binary-jolt-verifier/src/stages/reduce/ports/linear.rs::linear` -/
structure DigitRead where
  /-- The number of digit values, $2^w$ for a digit of `w` bits. -/
  radix : ℕ
  /-- Whether the layout omits the zero value's column. -/
  affine : Bool
  /-- The read's value on each digit value. -/
  weight : ℕ → F128

namespace DigitRead

/-- **The public constant of a read**: its weight on the zero digit on an affine layout, and
zero otherwise. The verifier adds it to the sent linear part.

`crates/binary-jolt-verifier/src/stages/reduce/ports/reads.rs::PortReads::constant` -/
def constant (read : DigitRead) : F128 :=
  if read.affine then read.weight 0 else 0

/-- **The coefficient of the column of digit value `v`** in the read's linear part. On an affine
layout the zero value has no column, and each other column carries $w_v + w_0$. -/
def coefficient (read : DigitRead) (v : ℕ) : F128 :=
  if read.affine then (if v = 0 then 0 else read.weight v + read.weight 0) else read.weight v

/-- **The linear part of a read** on one record, from the record's committed indicator values
`indicator v`. This is what the endpoint field sends. -/
def linearPart (read : DigitRead) (indicator : ℕ → F128) : F128 :=
  ∑ v ∈ Finset.range read.radix, read.coefficient v * indicator v

/-- **The value of a read** on general committed indicators: its linear part plus its constant.

`ports/endpoint.rs::endpoint_values_for_verifier` -/
def value (read : DigitRead) (indicator : ℕ → F128) : F128 :=
  read.linearPart indicator + read.constant

/-- **On a record whose digit is `d`, a read is its weight on `d`.** The committed indicators
of such a record are one at `d` and zero elsewhere.

Why each premise is there: `hd` says `d` is a digit value, so its column exists. `honest` says
the indicators encode `d`. On an affine layout the zero value's indicator is never read. -/
theorem value_of_digit (read : DigitRead) (d : ℕ) (hd : d < read.radix)
    (indicator : ℕ → F128) (honest : ∀ v, indicator v = if v = d then 1 else 0) :
    read.value indicator = read.weight d := by
  simp only [value, linearPart, honest, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_range, hd, ite_true, constant, coefficient]
  cases read.affine
  · simp
  · by_cases hd0 : d = 0
    · subst hd0
      simp
    · simp only [hd0, ite_false, ite_true, add_assoc, CharTwo.add_self_eq_zero, add_zero]

end DigitRead

/-- **Where a flavour's selector comes from**: a committed flag field, or a public tile.

How to read it. An Xbigint class has no flag field. Its selector is the public live prefix
$[g < \mathrm{live}]$, a table over the records. The verifier evaluates it at the record point.

`crates/binary-jolt-verifier/src/stages/reduce/ports/family.rs::Selector`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::grouped` -/
inductive SelectorSource (recordBits : ℕ) where
  /-- The selector is the committed flag of this flavour, sent as a field. -/
  | flag
  /-- The selector is a public table over the records. -/
  | tile (table : Vertex recordBits → F128)

/-- **The reads of one base digit**, as Rust's read plan lists them.

`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::grouped` -/
structure ChunkShape where
  /-- The head entries of the digit, as (incoming, outgoing) carries, in compile order. -/
  heads : List (Bool × Bool)
  /-- The carry reads of the digit, as (generate, addend), first use first, deduplicated. -/
  carries : List (Bool × ℕ)
  /-- The byte-address reads of the digit: `false` without and `true` with a carry. -/
  addresses : List Bool
  /-- Whether the digit needs a mirror, so it has direct and mirrored reads. -/
  mirrored : Bool
  /-- The carries (incoming, outgoing) of the head entry that is the digit's direct read, if one
  is. Such a digit adds no direct key: its direct read takes the head entry's field. -/
  directHead : Option (Bool × Bool)

/-- **The shape of a family's endpoint plan**: what `PortFamily::grouped` iterates over.

How to read it. `chunks π` lists the reads of each base digit. `writes` says the family's
lowering writes, so it reads the value endpoint. `straddle` says the family is a straddle
family, which never reads the link endpoint. `padded π` says whether the padding blocks of port
`π` are non-empty. The word forms, the flags, the cycle endpoints read and the cycle digits are
not part of the shape: the family's lowering, its plan and its layouts give them, and
`candidates` takes them as arguments.

`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::PortFamily::grouped`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/direction.rs::writes` -/
structure EndpointShape (ports : ℕ) where
  /-- The reads of each digit of each base. -/
  chunks : Fin ports → List ChunkShape
  /-- Whether the family's lowering writes, so reads the value endpoint $r_5$. -/
  writes : Bool
  /-- Whether the family is a straddle family. -/
  straddle : Bool
  /-- Whether port `π` has non-empty padding blocks. -/
  padded : Fin ports → Bool

/-- The pointer a read belongs to: the cycle pointer, or the base of a port. -/
inductive PointerOf where
  /-- The cycle pointer. -/
  | cycle
  /-- The base of port `π`. -/
  | base (π : ℕ)
  deriving DecidableEq

/-- The keys of one base digit, in `grouped`'s order: heads, carries, addresses, then the
direct read (unless a head entry is it) and the mirrored read when the digit needs a mirror. -/
def ChunkShape.keys (chunk : ChunkShape) (π u : ℕ) : List EndpointKey :=
  chunk.heads.map (fun h => .head π u h.1 h.2) ++
    chunk.carries.map (fun c => .carry π u c.1 c.2) ++
    chunk.addresses.map (fun δ => .address π u δ) ++
    (if chunk.mirrored then
      (if chunk.directHead.isSome then [] else [.direct π u]) ++ [.mirror π u]
    else [])

namespace EndpointShape

variable {ports : ℕ} (shape : EndpointShape ports)

/-- **The cycle endpoints a family reads, in Rust's order.** The read endpoint $r_4$ comes
first. The value endpoint $r_5$ follows when the family writes. The class link endpoint $r_3$
follows when the batch has a class link, the family's selector is a live tile, and it is not a
straddle family.

How to read it. `linked` is the batch's flag: some router link carries a class weight. Rust
sets it once for the whole batch. `tiled` says the family's selector is a live tile.

`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::PortFamily::grouped`,
`batch/geometry.rs::port_schedule_with_links_cached` -/
def places (linked tiled : Bool) : List CyclePlace :=
  [CyclePlace.read] ++ (if shape.writes then [CyclePlace.value] else []) ++
    (if linked && tiled && !shape.straddle then [CyclePlace.link] else [])

/-- **The candidate reads in Rust's order**, each with the digit it reads: word forms, flags,
then each base digit's reads, then the cycle digits by endpoint, then the padding reads of the
padded ports.

How to read it. `places` lists the cycle endpoints read (`EndpointShape.places`). `forms`
counts the distinct word forms, `flags` lists the flavours whose flag is sent, and
`cycleChunks` counts the cycle digits.

`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::PortFamily::grouped` -/
def candidates (places : List CyclePlace) (forms : ℕ) (flags : List ℕ) (cycleChunks : ℕ) :
    List (EndpointKey × Option (PointerOf × ℕ)) :=
  (List.range forms).map (fun w => (.word w, none)) ++
    flags.map (fun f => (.flag f, none)) ++
    (List.finRange ports).flatMap (fun π =>
      ((shape.chunks π).zipIdx).flatMap fun (chunk, u) =>
        (chunk.keys π u).map fun key => (key, some (.base π, u))) ++
    places.flatMap (fun place =>
      (List.range cycleChunks).map fun u => (.cycle place u, some (.cycle, u))) ++
    ((List.finRange ports).filter shape.padded).map (fun π => (.padding π, none))

end EndpointShape

/-- **One sent field**: the key that opened it, and the later keys that share its linear part.

`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::EndpointPlan::add` -/
structure EndpointGroup where
  /-- The key that opened the field. -/
  first : EndpointKey
  /-- The digit that the field reads, if it is a digit read. -/
  digit : Option (PointerOf × ℕ)
  /-- The alias class of the opening key within its digit. -/
  classIndex : Option ℕ
  /-- The later keys that share the field, in order. -/
  aliases : List EndpointKey

/-- Add one key to the groups. A word form, a flag or a padding read always opens a field. A
digit read is skipped when its linear part is constant, joins the group of its digit and alias
class when there is one, and opens a new field otherwise.

`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::EndpointPlan::add`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::add_linear` -/
def addCandidate (constantRead : EndpointKey → Bool) (aliasClass : EndpointKey → Option ℕ)
    (groups : List EndpointGroup) (candidate : EndpointKey × Option (PointerOf × ℕ)) :
    List EndpointGroup :=
  let (key, digit) := candidate
  match digit with
  | none => groups ++ [⟨key, none, none, []⟩]
  | some d =>
    if constantRead key then groups else
    match aliasClass key with
    | some c =>
      match groups.findIdx? (fun g => g.digit == some d && g.classIndex == some c) with
      | some i => groups.modify i fun g => { g with aliases := g.aliases ++ [key] }
      | none => groups ++ [⟨key, some d, some c, []⟩]
    | none => groups ++ [⟨key, some d, none, []⟩]

/-- **The sent fields of a family**, as Rust groups them: one field per group, first use first.

How to read it. `constantRead key` says the key's linear part has empty support. `aliasClass key`
is its alias class within its digit. Both are Rust's symbolic tests (`Linear::support`,
`Linear::alias_index`); the law `AliasesShareLinearParts` says what they must mean.

`crates/binary-jolt-verifier/src/stages/reduce/ports/endpoint.rs::add_linear`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/linear.rs::alias_index` -/
def groupCandidates (constantRead : EndpointKey → Bool) (aliasClass : EndpointKey → Option ℕ)
    (candidates : List (EndpointKey × Option (PointerOf × ℕ))) : List EndpointGroup :=
  candidates.foldl (addCandidate constantRead aliasClass) []

/-- The index of the field that carries `key`, if any group holds it. -/
def fieldIndex (groups : List EndpointGroup) (key : EndpointKey) : Option ℕ :=
  groups.findIdx? fun g => g.first == key || g.aliases.contains key

/-- **A reader's value**: the sent linear part of its group plus the read's own constant. A key
that no group holds gets no field, so it reads its constant alone.

This is a fallback, not a claim that the key's linear part is zero. The read is right only when
it is: for a candidate the plan skips as a constant read, under the law
`AliasesShareLinearParts`. The theorem `readerValue_of_listed` proves the read for every listed
candidate.

`ports/endpoint.rs::endpoint_values_for_verifier` -/
def readerValue (groups : List EndpointGroup) (constant : EndpointKey → F128)
    (sent : List F128) (key : EndpointKey) : F128 :=
  (match fieldIndex groups key with
    | some i => sent.getD i 0
    | none => 0) + constant key

/-- **The alias law of an endpoint plan.** Keys in one group have the same linear part, and a
key the plan skips has the zero linear part, on every committed record.

How to read it. `linear key` is the linear part of read `key`, as a function of everything it
depends on: the committed data, the draws, the lane and the record. This is the meaning of
Rust's symbolic tests `Linear::support` and `Linear::alias_index`.

`crates/binary-jolt-verifier/src/stages/reduce/ports/linear.rs::Linear::support`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/linear.rs::Linear::alias_index` -/
def AliasesShareLinearParts {α : Type} [Zero α]
    (constantRead : EndpointKey → Bool) (aliasClass : EndpointKey → Option ℕ)
    (candidates : List (EndpointKey × Option (PointerOf × ℕ))) (linear : EndpointKey → α) :
    Prop :=
  (∀ c ∈ candidates, c.2.isSome → constantRead c.1 = true → linear c.1 = 0) ∧
    ∀ group ∈ groupCandidates constantRead aliasClass candidates, ∀ key ∈ group.aliases,
      linear key = linear group.first

end BinaryJoltQed.Piop.Reduce.Ports.Ported
