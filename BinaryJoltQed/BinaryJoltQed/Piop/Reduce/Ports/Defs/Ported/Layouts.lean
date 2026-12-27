import BinaryJoltQed.Piop.Reduce.Ports.Defs.Ported.Geometry
import BinaryJoltQed.Protocol.Tables.Succinct

/-!
# The pointer layouts of a ported family: digits, heads and carries

Rust's `PortFamily::new` takes a family's lowering, its record count, its selector, the cycle
pointer layout $\sigma$, one base pointer layout $A_\pi$ per port, the RAM layout and the
committed segments
(`crates/binary-jolt-verifier/src/stages/reduce/ports/family.rs::PortFamily::new`). It derives
nothing itself: it checks that each base indexes the RAM domain and stores the inputs. The member
planner and the read plan derive the geometry from the layouts. This file states those derivations
over the digit widths.

## The plan

Both pointers of a ported family are affine: a digit of width $w$ commits the $2^w - 1$
indicators of its nonzero values, and value zero is implicit (`PackedPointer::new`, which calls
`PointerLayout::affine_digits`). Digit $u$ covers bits $[s_u, s_u + w_u)$, low digit first.

* **Cycle digits.** The cycle layout gives one digit per width. The prefix
  $\Phi_r(g) = \prod_u \mathrm{eq}(r_u, \sigma_u(g))$ reads every digit at $r_4$ or $r_5$
  (`builder.rs::Builder::cycle_prefix`).
* **Base digits.** Base $\pi$ gives one digit per width, read at the RAM point $a_{\rm ram}$.
* **Heads.** The head $H_\pi(\ell, g) = \mathrm{eq}(a_{\rm ram}, A_\pi(g) + \ell)$ adds the
  lane index $\ell < N_\pi$ to the base. Rust writes it as a sum over carry paths
  (`shifted.rs::PointerFactorPlan::new`). Digit $u$ has a $2 \times 2$ matrix of entries,
  indexed by the incoming and outgoing carry. A carry can enter digit $u$ only if an earlier
  digit reads lane bits. A carry can leave only from a digit that is not the last, and only if
  it reads lane bits or receives a carry. Each path from carry zero back to carry zero is one
  product, with one factor per digit (`shifted.rs::visit_products`). The paths come in
  depth-first order, outgoing carry zero first. Here a head factor is keyed by its digit and its
  two carries, not by Rust's entry number.
* **Carries.** The bound on port $\pi$ with $n$ words reads the final carry of $A_\pi + (n-1)$
  (`scalar.rs::ScalarPlan::bounds`). Digit $u$ adds the digit $a_u$ of $n - 1$. Each digit
  with $a_u \ne 0$ generates a carry product: its generate read, then the propagate reads of
  every later digit (`scalar.rs::carry_factors`). A generate read is
  $[A_u + a_u \ge 2^{w_u}]$ and a propagate read is $[A_u + a_u = 2^{w_u} - 1]$
  (`scalar.rs::ScalarPlan::bind`).
* **Mirrors.** A base digit needs a mirror unless it is one bit wide
  (`crates/binary-jolt-arith/src/mirror.rs::DigitZero::needs_mirror`). Each digit of each
  base takes its mirror draw $\beta_u$ if it needs one, then its padding draw $\beta''_u$, port
  after port (`MirrorCoefficients::split`, `stages/link/pointer.rs::MirrorCoefficients::split`, and
  `draw_parameters`). The mirror target is $c_u = \prod_h a_{u,h}(1 + a_{u,h})$ over digit
  $u$'s coordinates of $a_{\rm ram}$ (`stages/link/pointer.rs::mirror_constant`).

The model reads each pointer as the number it encodes on each record, so every indicator read
is the honest one-hot read. A field element `1 + x` is $1 - x$, since the field has
characteristic two.

## Main definitions

* `PortedLayouts`: what `PortFamily::new` takes, as digit widths.
* `digitStart`, `digitOf`, `digitWeight`, `mirroredWeight`: one digit of a pointer.
* `carryPaths`, `headEntry`: the carry paths and the factors of a head.
* `boundAddend`, `boundGenerators`, `carryRead`: the carry products of a bound.
* `baseDraws`, `mirrorSlotOf`, `paddingSlotOf`: the place of each mirror and padding draw.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Verifier.Transcript

/-! ## The layouts -/

/-- **The pointer layouts of a ported family**: what Rust's `PortFamily::new` takes, beyond the
lowering's word counts.

How to read it. A layout is its list of digit widths, low digit first. `cycleWidths` is the
cycle pointer and `baseWidths π` the base of port `π`. `portLaneBits π` is $\log_2 N_\pi$,
which the lowering fixes. `protects` says whether the family is a protected writer.
`positive` says every base digit is at least one bit wide. Rust's affine pointer layouts reject
a zero width.

`crates/binary-jolt-verifier/src/stages/reduce/ports/family.rs::PortFamily::new`,
`binary/descriptor.rs::PointerLayout::affine_digits` -/
structure PortedLayouts (ports : ℕ) where
  /-- The digit widths of the cycle pointer, low digit first. -/
  cycleWidths : List ℕ
  /-- The digit widths of the base of each port, low digit first. -/
  baseWidths : Fin ports → List ℕ
  /-- The number $\log_2 N_\pi$ of lane bits of port `π`. -/
  portLaneBits : Fin ports → ℕ
  /-- Whether the family is a protected writer. -/
  protects : Bool
  /-- Every base digit has positive width. -/
  positive : ∀ π, ∀ w ∈ baseWidths π, 0 < w

/-- **The points the family's reads use**, coordinate by coordinate. Each is drawn before the
port reduction, so it is a parameter.

`crates/binary-jolt-verifier/src/stages/reduce/ports/family.rs::PortPoints` -/
structure PortedPoints where
  /-- The RAM point $a_{\rm ram}$. -/
  address : ℕ → F128
  /-- The cycle point at each endpoint: $r_4$ and $r_5$. -/
  cycle : CycleEndpoint → ℕ → F128
  /-- The cycle point $r_3$ of an Xbigint class link. -/
  link : ℕ → F128
  /-- The word-bit point $b$ of six coordinates, at which the byte address is lifted. -/
  bit : Fin 6 → F128

/-! ## One digit -/

/-- The first bit of digit `u`: the sum of the earlier widths. -/
def digitStart (widths : List ℕ) (u : ℕ) : ℕ :=
  (widths.take u).sum

/-- The width of digit `u`, zero past the last digit. -/
def digitWidth (widths : List ℕ) (u : ℕ) : ℕ :=
  widths.getD u 0

/-- **Digit `u` of a pointer value**: its bits from `digitStart u` on. -/
def digitOf (widths : List ℕ) (value u : ℕ) : ℕ :=
  value / 2 ^ digitStart widths u % 2 ^ digitWidth widths u

/-- **The equality weight of a digit value**: $\mathrm{eq}(r_u, v)$ over the `width`
coordinates of `point` from `start` on.

How to read it. At width zero the product is empty, so the weight is one. A digit index past the
last digit has width zero (`digitWidth`), so callers that read a real digit must keep the index
inside the layout.

`crates/binary-jolt-verifier/src/stages/link/pointer.rs::AuxRead::digit` -/
def digitWeight (point : ℕ → F128) (start width value : ℕ) : F128 :=
  ∏ i : Fin width, if value.testBit i then point (start + i) else 1 + point (start + i)

/-- **The mirrored weight of a digit value**: $\mathrm{eq}(1 + r_u, v)$, the weight of the
reflected value $v \oplus (2^w - 1)$.

`crates/binary-jolt-verifier/src/stages/link/pointer.rs::mirrored_point` -/
def mirroredWeight (point : ℕ → F128) (start width value : ℕ) : F128 :=
  digitWeight point start width (value ^^^ (2 ^ width - 1))

/-- **The direct read of digit `u`** of a pointer value at a point. -/
def digitRead (widths : List ℕ) (point : ℕ → F128) (value u : ℕ) : F128 :=
  digitWeight point (digitStart widths u) (digitWidth widths u) (digitOf widths value u)

/-! ## Heads -/

/-- **The carry paths of a head**, each as the outgoing carry of every digit.

How to read it. `start` is the first bit of the next digit, `reaches` says an earlier digit
reads lane bits, and `carry` is the incoming carry. A digit reads lane bits when it starts below
`lanes`. A carry enters only if `reaches`. A carry leaves only from a digit that is not the last
and that reads lane bits or receives a carry. Outgoing carry zero comes first.

`crates/binary-jolt-verifier/src/stages/link/pointer/shifted.rs::PointerFactorPlan::new`,
`crates/binary-jolt-verifier/src/stages/link/pointer/shifted.rs::visit_products` -/
def carryPaths (lanes : ℕ) : List ℕ → ℕ → Bool → Bool → List (List Bool)
  | [], _, _, _ => [[]]
  | width :: rest, start, reaches, carry =>
    if carry && !reaches then [] else
      let varies := decide (start < lanes)
      let outs := if rest.isEmpty || (!carry && !varies) then [false] else [false, true]
      outs.flatMap fun out =>
        (carryPaths lanes rest (start + width) (reaches || varies) out).map (out :: ·)

/-- The carry paths of a head over a base with `widths` and `lanes` lane bits. -/
def headPaths (lanes : ℕ) (widths : List ℕ) : List (List Bool) :=
  carryPaths lanes widths 0 false false

/-- **The lane bits that digit `u` of a head reads**: the bits of the lane index $\ell$ in the
digit's range, below `lanes`.

`crates/binary-jolt-verifier/src/stages/reduce/ports/family.rs::chunk_lanes` -/
def laneDigit (widths : List ℕ) (lanes lane u : ℕ) : ℕ :=
  lane % 2 ^ lanes / 2 ^ digitStart widths u % 2 ^ digitWidth widths u

/-- **One head factor**: the entry of digit `u` with carries `carryIn` and `carryOut`. With
$s = A_u + \ell_u + c_{\rm in}$, it is $\mathrm{eq}(a_u, s \bmod 2^{w})$ when $s$ carries
`carryOut`, and zero otherwise.

`crates/binary-jolt-verifier/src/stages/link/pointer/shifted.rs::PointerFactorPlan::new` -/
def headEntry (widths : List ℕ) (lanes : ℕ) (address : ℕ → F128) (base lane u : ℕ)
    (carryIn carryOut : Bool) : F128 :=
  let sum := digitOf widths base u + laneDigit widths lanes lane u + carryIn.toNat
  if sum / 2 ^ digitWidth widths u = carryOut.toNat then
    digitWeight address (digitStart widths u) (digitWidth widths u) (sum % 2 ^ digitWidth widths u)
  else 0

/-! ## Carries -/

/-- **Digit `u` of the bound's addend** $n - 1$, for a port with `words` words.

`crates/binary-jolt-verifier/src/stages/link/pointer/scalar.rs::ScalarPlan::bounds` -/
def boundAddend (widths : List ℕ) (words u : ℕ) : ℕ :=
  digitOf widths (words - 1) u

/-- **The digits that generate a carry**: those whose addend digit is nonzero, in order. Each
starts one carry product. A port with no words has none.

`crates/binary-jolt-verifier/src/stages/link/pointer/scalar.rs::carry_factors` -/
def boundGenerators (widths : List ℕ) (words : ℕ) : List ℕ :=
  (List.range widths.length).filter fun u => boundAddend widths words u != 0

/-- **A carry read of digit `u` with addend digit `addend`**: the generate read
$[A_u + a_u \ge 2^{w}]$, or the propagate read $[A_u + a_u = 2^{w} - 1]$.

`crates/binary-jolt-verifier/src/stages/link/pointer/scalar.rs::ScalarPlan::bind` -/
def carryRead (widths : List ℕ) (base u addend : ℕ) (generate : Bool) : F128 :=
  let digit := digitOf widths base u + addend
  if generate then (if 2 ^ digitWidth widths u ≤ digit then 1 else 0)
  else if digit + 1 = 2 ^ digitWidth widths u then 1 else 0

/-! ## Mirror draws -/

/-- **The mirror draws of one base digit**: two if it needs a mirror, else one padding draw. A
one-bit affine digit needs no mirror.

`crates/binary-jolt-arith/src/mirror.rs::DigitZero::needs_mirror`,
`crates/binary-jolt-verifier/src/stages/link/pointer.rs::MirrorCoefficients::draws` -/
def digitDraws (width : ℕ) : ℕ :=
  1 + (width != 1).toNat

/-- The number of mirror draws of a base. -/
def baseDraws (widths : List ℕ) : ℕ :=
  (widths.map digitDraws).sum

namespace PortedLayouts

variable {ports : ℕ} (layouts : PortedLayouts ports)

/-- The number of mirror draws of the family: every base's, port after port. -/
def mirrorDraws : ℕ :=
  ∑ π, baseDraws (layouts.baseWidths π)

/-- The first mirror draw of port `π`. -/
def portDrawStart (π : Fin ports) : ℕ :=
  ∑ earlier ∈ Finset.Iio π, baseDraws (layouts.baseWidths earlier)

/-- The draws of port `π` end within the family's mirror draws. -/
theorem portDrawStart_add_le (π : Fin ports) :
    layouts.portDrawStart π + baseDraws (layouts.baseWidths π) ≤ layouts.mirrorDraws := by
  have hnot : π ∉ Finset.Iio π := by simp
  rw [portDrawStart, mirrorDraws, add_comm]
  calc _ = ∑ x ∈ insert π (Finset.Iio π), baseDraws (layouts.baseWidths x) :=
        (Finset.sum_insert hnot).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- The draws of the digits before digit `u` end before the base's last draw. -/
theorem digitDraws_take_lt (widths : List ℕ) (u : ℕ) (hu : u < widths.length) :
    ((widths.take u).map digitDraws).sum < baseDraws widths := by
  have hsplit := List.sum_take_add_sum_drop (widths.map digitDraws) u
  rw [List.drop_eq_getElem_cons (by simpa using hu), List.sum_cons] at hsplit
  have : 0 < (widths.map digitDraws)[u]'(by simpa using hu) := by
    simp [digitDraws]
  rw [baseDraws, ← hsplit, ← List.map_take]
  omega

/-- The draws of the digits up to digit `u` end within the base's draws. -/
theorem digitDraws_take_add_le (widths : List ℕ) (u : ℕ) (hu : u < widths.length) :
    ((widths.take u).map digitDraws).sum + digitDraws widths[u] ≤ baseDraws widths := by
  have hsplit := List.sum_take_add_sum_drop (widths.map digitDraws) u
  rw [List.drop_eq_getElem_cons (by simpa using hu), List.sum_cons, List.getElem_map,
    ← List.map_take] at hsplit
  rw [baseDraws]
  omega

/-- **The mirror draw $\beta_u$ of digit `u` of port `π`**: after the draws of the earlier
ports and of the earlier digits of the same base.

`crates/binary-jolt-verifier/src/stages/link/pointer.rs::MirrorCoefficients::split`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/draws.rs::draw_parameters` -/
def mirrorSlotOf (π : Fin ports) (u : Fin (layouts.baseWidths π).length) :
    Fin layouts.mirrorDraws :=
  ⟨layouts.portDrawStart π + (((layouts.baseWidths π).take u).map digitDraws).sum, by
    have := digitDraws_take_lt (layouts.baseWidths π) u u.isLt
    have := layouts.portDrawStart_add_le π
    omega⟩

/-- **The padding draw $\beta''_u$ of digit `u` of port `π`**: the digit's last draw, after its
mirror draw if it has one.

`crates/binary-jolt-verifier/src/stages/link/pointer.rs::MirrorCoefficients::split`,
`crates/binary-jolt-verifier/src/stages/reduce/ports/batch/draws.rs::draw_parameters` -/
def paddingSlotOf (π : Fin ports) (u : Fin (layouts.baseWidths π).length) :
    Fin layouts.mirrorDraws :=
  ⟨layouts.portDrawStart π + (((layouts.baseWidths π).take u).map digitDraws).sum +
      ((layouts.baseWidths π)[(u : ℕ)] != 1).toNat, by
    have := digitDraws_take_add_le (layouts.baseWidths π) u u.isLt
    have := layouts.portDrawStart_add_le π
    have : digitDraws (layouts.baseWidths π)[(u : ℕ)] =
        1 + ((layouts.baseWidths π)[(u : ℕ)] != 1).toNat := rfl
    omega⟩

end PortedLayouts

end BinaryJoltQed.Piop.Reduce.Ports.Ported
