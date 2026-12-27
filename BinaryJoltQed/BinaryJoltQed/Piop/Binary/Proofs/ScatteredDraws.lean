import BinaryJoltQed.Piop.Binary.Proofs.BooleanIncrement
import BinaryJoltQed.Piop.Binary.Proofs.ScatteredHigh
import BinaryJoltQed.Piop.Router.Slots.Proofs.GatherSoundness

/-!
# The draws of the high increment's point, charged in the rounds that draw them

The Xgf128 record stage checks one identity at the point $(r_{\mathrm{bit}}, r_5)$: the value
stage's $\mathrm{IncHi}$ equals the record side $\sum_i P_i(r_5)\,W_i(r_{\mathrm{bit}})$. This
file shows that the identity at the point stands for the identity of the two tables on the cube,
at no error beyond the one the rounds that draw the point already carry.

## Where Rust draws the point

Rust passes `(r_bit, r_3, value.r_5())` to the record reduction
(`memory/stream.rs::verify`, `:155`). Only
$r_{\mathrm{bit}}$ and $r_5$ enter the compared values.

* $r_{\mathrm{bit}}$ is six coordinates of the short slot point `slots.x`
  (`memory/stream.rs::verify`, `:36-40`). That point is the `router.slots` sumcheck point,
  permuted into slot order (`short_point`). So each coordinate is the challenge of one round of
  that sumcheck, of degree 2.
* $r_5$ is the round point of the `memory.value` sumcheck
  (`value/val_evaluation.rs::RegistersValEvaluation::derive_opening_points`, `:164`), one
  coordinate per round, drawn after the slot rounds.

## The argument

Let $E$ be the extension of the difference of the two tables, over the $n = 6 + t$ coordinates.
The state after some rounds is: $E$ vanishes on the slice where the coordinates drawn so far take
their drawn values. Before any round this says the tables agree. After the last round it says the
identity holds at the point. One round draws one coordinate. $E$ has degree at most one in it, so
a slice where $E$ does not vanish yields a vanishing slice for at most one value of the
coordinate (`prob_vanishesOn_insert_le`). That is a charge of $1/|F|$.

A round of degree $d \ge 1$ is already charged $d/|F| \ge 1/|F|$ for its own claim. Two
certificates of one script at one error combine without a sum (`Router.Slots.Checked.and`), since
only the certificate whose state is false is used. So the identity's certificate runs at the
error the rounds already carry, and the ledger needs no new row.

## Main definitions

* `AffineIn`: a function of the point has degree at most one in one coordinate.
* `VanishesOn`: a function vanishes on the slice where some coordinates are fixed.
* `highDifference`: the difference of the two sides as one function of the joined point.

## Main statements

* `coordinate_checked`: the draw of one coordinate as a soundness step at price $1/|F|$.
* `coordinatePrice_of_degree`: a round's own price covers that charge.
* `highDifference_start`, `highDifference_finish`: the first and last states.
* `BinaryView.highCertified_finish_checked`: the record stage's claim at the point is the last
  state.
* `BinaryView.highCertifiedOnCube_checked`, `TraceSources.highBoolean_checked`: the first state
  gives the claim on the cube, and so a Boolean high increment.

## What remains for a caller

The caller runs `coordinate_checked` at each round that draws a coordinate, in Rust's order, and
keeps the state across the other steps of the run. It also supplies `hEncodes` and `hWords`, as
`highBoolean_of_certifiedOnCube` asks.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Binary

open scoped ENNReal
open Interactive Interaction OracleComp
open Verifier.Transcript (F128)
open Router.Slots (Checked Errors)
open Protocol.EvalContext (mleAt)
open Integer.Bridge (wordBits)
open Records.PublicTiles (prefixSum cubeWeight)
open Function (update)

section Slices

variable {n : ℕ}

/-- **A function of the point has degree at most one in coordinate `i`.** Along every line in
that coordinate it is $\alpha + y\beta$. -/
def AffineIn (i : Fin n) (E : (Fin n → F128) → F128) : Prop :=
  ∀ u y, E (update u i y) = E (update u i 0) + y * (E (update u i 1) - E (update u i 0))

/-- **A function vanishes on a slice.** `E` is zero at every point whose coordinates in `S` are
those of `a`. -/
def VanishesOn (E : (Fin n → F128) → F128) (S : Finset (Fin n)) (a : Fin n → F128) : Prop :=
  ∀ u : Fin n → F128, (∀ j ∈ S, u j = a j) → E u = 0

/-- **The equality weight has degree at most one in each coordinate.** -/
theorem cubeWeight_update (u : Fin n → F128) (i : Fin n) (y : F128) (g : ℕ) :
    cubeWeight (update u i y) g = cubeWeight (update u i 0) g +
      y * (cubeWeight (update u i 1) g - cubeWeight (update u i 0) g) := by
  have split (z : F128) : cubeWeight (update u i z) g = (if g.testBit i then z else 1 - z) *
      ∏ k ∈ Finset.univ.erase i, (if g.testBit k then u k else 1 - u k) := by
    unfold cubeWeight
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
    refine congrArg _ (Finset.prod_congr rfl fun k hk => ?_)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [split, split, split]
  split_ifs <;> ring

/-- **A weighted sum of equality weights has degree at most one in each coordinate.** -/
theorem affineIn_prefixSum (i : Fin n) (weight : ℕ → F128) (N : ℕ) :
    AffineIn i fun x => prefixSum x weight N := by
  intro u y
  simp only [prefixSum, cubeWeight_update u i y, add_mul, sub_mul, mul_assoc,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- **One drawn coordinate rarely makes a slice vanish.** Suppose `E` has degree at most one in
coordinate `i`, which `S` does not fix, and `E` does not vanish on the slice of `S` at `a`. Then
a uniform value of coordinate `i` makes the narrower slice vanish with probability at most
$1/|F|$.

How to read it: `Pr{let x ← $ᵗ F128}[P x]` is the probability that a uniform `x` satisfies
`P`. -/
theorem prob_vanishesOn_insert_le {E : (Fin n → F128) → F128} {i : Fin n} (hE : AffineIn i E)
    {S : Finset (Fin n)} (hi : i ∉ S) {a : Fin n → F128} (bad : ¬ VanishesOn E S a) :
    Pr{let x ← $ᵗ F128}[VanishesOn E (insert i S) (update a i x)] ≤
      1 / (Fintype.card F128 : ℝ≥0∞) := by
  classical
  simp only [VanishesOn, not_forall] at bad
  obtain ⟨u, hu, hne⟩ := bad
  have root (x : F128) (hx : VanishesOn E (insert i S) (update a i x)) :
      E (update u i 0) + x * (E (update u i 1) - E (update u i 0)) = 0 := by
    rw [← hE u x]
    refine hx _ fun j hj => ?_
    rcases Finset.mem_insert.mp hj with rfl | hj
    · rw [Function.update_self, Function.update_self]
    · have hji : j ≠ i := fun h => hi (h ▸ hj)
      rw [Function.update_of_ne hji, Function.update_of_ne hji, hu j hj]
  have here : E (update u i 0) + u i * (E (update u i 1) - E (update u i 0)) ≠ 0 := by
    rwa [← hE u (u i), Function.update_eq_self]
  have hcard : (Finset.univ.filter fun x =>
      VanishesOn E (insert i S) (update a i x)).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun x hx y hy => ?_
    have hx := root x (Finset.mem_filter.mp hx).2
    have hy := root y (Finset.mem_filter.mp hy).2
    have slope : E (update u i 1) - E (update u i 0) ≠ 0 := fun h => by
      rw [h, mul_zero, add_zero] at hx here
      exact here hx
    have diff : (x - y) * (E (update u i 1) - E (update u i 0)) = 0 := by
      linear_combination hx - hy
    exact sub_eq_zero.mp ((mul_eq_zero.mp diff).resolve_right slope)
  rw [SampleableType.prEvent_uniformSample]
  exact (ENNReal.div_le_div_right (Nat.cast_le.mpr hcard) _).trans_eq (by rw [Nat.cast_one])

end Slices

variable {O M : OracleBundle} {A : Type} {tail : OracleProtocolSpec}
  [Choreo.HasUniformChallenges tail]

/-- **The draw of one coordinate of the point is checked.** The verifier draws coordinate `i`
and continues with `k`. Suppose each continuation is checked from the narrower slice. Then the
whole is checked from the slice of `S` at `a`, at a price of $1/|F|$ for the draw.

Why each premise is there:
* `hE`: the compared function has degree at most one in the drawn coordinate.
* `hi`: the coordinate is not drawn yet.
* `price`: the error at the draw; `coordinatePrice_of_degree` gives it from the round's price.

In Rust each coordinate is the challenge of one round of the `router.slots` or `memory.value`
sumcheck.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`,
`value/val_evaluation.rs::RegistersValEvaluation::derive_opening_points` -/
theorem coordinate_checked {n : ℕ} {E : (Fin n → F128) → F128} {i : Fin n} (hE : AffineIn i E)
    {S : Finset (Fin n)} (hi : i ∉ S) (a : Fin n → F128)
    {k : F128 → Choreo .oracle (.base O) M Unit Unit A tail} {d : O.Data}
    {post : A → M.Data → Prop}
    {err : Errors (OracleProtocolSpec.challenge F128 tail)}
    (price : 1 / (Fintype.card F128 : ℝ≥0∞) ≤ err ⟨.inl ⟨⟩, rfl⟩)
    (branches : ∀ x, Checked (k x) d (VanishesOn E (insert i S) (update a i x)) post
      (errChild oracleRoles err x)) :
    Checked (.challenge F128 k) d (VanishesOn E S a) post err :=
  Checked.draw _ (fun bad => (prob_vanishesOn_insert_le hE hi bad).trans price) branches

/-- **A round's own price covers the coordinate's charge.** A sumcheck round of degree $d \ge 1$
is priced at least $d/|F|$, which is at least $1/|F|$.

How to read it: with this, `coordinate_checked` runs at the round's error, and
`Router.Slots.Checked.and` joins it to the round's own certificate with no added error.
`crates/binary-jolt-verifier/src/stages/router/slots/verify.rs::Output::new` -/
theorem coordinatePrice_of_degree {degree : ℕ} {e : ℝ≥0∞} (hdegree : 1 ≤ degree)
    (price : (degree : ℝ≥0∞) / (Fintype.card F128 : ℝ≥0∞) ≤ e) :
    1 / (Fintype.card F128 : ℝ≥0∞) ≤ e :=
  (ENNReal.div_le_div_right (by exact_mod_cast hdegree) _).trans price

/-- **The difference of the two sides as one function of the joined point.** At
$(p, r)$ it is the extension of the difference of the tables `high` and `other`
(`highDifference_append`). -/
def highDifference {logT : ℕ} (high other : Fin 64 → Fin (2 ^ logT) → F128)
    (x : Fin (wordBits + logT) → F128) : F128 :=
  prefixSum x (jointRanks fun i j => high i j - other i j) (2 ^ (wordBits + logT))

/-- **At a joined point the difference is the difference of the two extensions.** -/
theorem highDifference_append {logT : ℕ} (high other : Fin 64 → Fin (2 ^ logT) → F128)
    (p : Fin wordBits → F128) (r : Fin logT → F128) :
    highDifference high other (Fin.append p r) =
      highExtension high p r - highExtension other p r := by
  rw [highDifference, ← highExtension_eq_prefixSum, highExtension_sub]

/-- The difference has degree at most one in each coordinate of the joined point. -/
theorem affineIn_highDifference {logT : ℕ} (high other : Fin 64 → Fin (2 ^ logT) → F128)
    (i : Fin (wordBits + logT)) : AffineIn i (highDifference high other) :=
  affineIn_prefixSum i _ _

/-- **Before the first round the state says the tables agree.** If the difference vanishes on
the slice that fixes no coordinate, the two tables are equal. -/
theorem highDifference_start {logT : ℕ} {high other : Fin 64 → Fin (2 ^ logT) → F128}
    {a : Fin (wordBits + logT) → F128} (h : VanishesOn (highDifference high other) ∅ a) :
    high = other := by
  funext i j
  have vertex := h (Fin.append (Protocol.bits i) (Protocol.bits j)) fun _ hk =>
    absurd hk (Finset.notMem_empty _)
  rw [highDifference_append] at vertex
  rwa [highExtension_bits, highExtension_bits, sub_eq_zero] at vertex

/-- **After the last round the state is the identity at the point.** If the two sides agree at
$(p, r)$, the difference vanishes on the slice that fixes every coordinate to $(p, r)$. -/
theorem highDifference_finish {logT : ℕ} {high other : Fin 64 → Fin (2 ^ logT) → F128}
    {p : Fin wordBits → F128} {r : Fin logT → F128}
    (h : highExtension high p r = highExtension other p r) :
    VanishesOn (highDifference high other) Finset.univ (Fin.append p r) := by
  intro u hu
  rw [funext fun j => hu j (Finset.mem_univ j), highDifference_append, h, sub_self]

namespace BinaryView

variable {V : OracleBundle} (view : BinaryView V) (digits : DigitPointer V view.logT)

/-- **Equal tables give the record stage's claim on the cube.** If the difference of `high` and
the scattered committed words vanishes everywhere, the record stage's claim holds at every
Boolean point.

Why the premise is there: `hEncodes` makes the record side the extension of `scatteredHigh`
(`recordSide_eq_highExtension`). -/
theorem highCertifiedOnCube_of_vanishes {data : V.Data} {cycle : ℕ → ℕ}
    (hEncodes : digits.Encodes data view.logRecords cycle)
    {high : Fin 64 → Fin (2 ^ view.logT) → F128} {a : Fin (wordBits + view.logT) → F128}
    (h : VanishesOn (highDifference high (view.scatteredHigh data cycle)) ∅ a) :
    view.HighCertifiedOnCube digits data high := fun _ _ => by
  rw [highCertified_iff, view.recordSide_eq_highExtension digits hEncodes,
    highDifference_start h]

/-- **The record stage's claim at the point is the last state.** A certificate of the rest of
the run from the claim at $(p, r)$ is one from the slice that fixes every coordinate to
$(p, r)$.

Why the premise is there: `hEncodes` is as in `highCertifiedOnCube_of_vanishes`.
`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
theorem highCertified_finish_checked {s : Choreo .oracle (.base O) M Unit Unit A tail}
    {d : O.Data} {post : A → M.Data → Prop} {err : Errors tail} {data : V.Data}
    {cycle : ℕ → ℕ} (hEncodes : digits.Encodes data view.logRecords cycle)
    {high : Fin 64 → Fin (2 ^ view.logT) → F128} {p : Fin wordBits → F128}
    {r : Fin view.logT → F128} (cert : Checked s d (view.HighCertified digits data high p r) post err) :
    Checked s d (VanishesOn (highDifference high (view.scatteredHigh data cycle)) Finset.univ
      (Fin.append p r)) post err :=
  cert.weaken (fun h => highDifference_finish (by
    rwa [highCertified_iff, view.recordSide_eq_highExtension digits hEncodes] at h))
    fun _ _ h => h

/-- **The first state gives the record stage's claim on the cube.** An accepting run where the
claim fails on the cube needs a bad draw, at the error the rounds already carry.

Why the premise is there: `hEncodes` is as in `highCertifiedOnCube_of_vanishes`. -/
theorem highCertifiedOnCube_checked {s : Choreo .oracle (.base O) M Unit Unit A tail}
    {d : O.Data} {post : A → M.Data → Prop} {err : Errors tail} {data : V.Data}
    {cycle : ℕ → ℕ} (hEncodes : digits.Encodes data view.logRecords cycle)
    {high : Fin 64 → Fin (2 ^ view.logT) → F128} {a : Fin (wordBits + view.logT) → F128}
    (cert : Checked s d (VanishesOn (highDifference high (view.scatteredHigh data cycle)) ∅ a)
      post err) :
    Checked s d (view.HighCertifiedOnCube digits data high) post err :=
  cert.weaken (view.highCertifiedOnCube_of_vanishes digits hEncodes) fun _ _ h => h

end BinaryView

namespace TraceSources

variable {admitted : Verifier.Admitted} {V : OracleBundle} (sources : TraceSources admitted V)

/-- **With a GF family, an accepting run gives Rust's high increment as bits.** An accepting run
where some entry of the sources' high table is not a bit needs a bad draw.

Why each premise is there: `cert` is the run's certificate from the first state, built with
`coordinate_checked` and `BinaryView.highCertified_finish_checked`. `hEncodes` and `hWords` are
as in `BinaryView.highBoolean_of_certified`. -/
theorem highBoolean_checked {view : BinaryView V} {digits : DigitPointer V view.logT}
    (hLogT : view.logT = admitted.logT) (data : V.Data) {cycle : ℕ → ℕ}
    (hEncodes : digits.Encodes data view.logRecords cycle)
    (hWords : ∀ record < 2 ^ view.logRecords, ∀ bit : Fin 64,
      Protocol.Tables.IsBit (view.committed data record bit))
    {s : Choreo .oracle (.base O) M Unit Unit A tail} {d : O.Data} {post : A → M.Data → Prop}
    {err : Errors tail} {a : Fin (wordBits + view.logT) → F128}
    (cert : Checked s d (VanishesOn (highDifference
      (fun i j => sources.high data i (Fin.cast (by rw [hLogT]) j))
      (view.scatteredHigh data cycle)) ∅ a) post err) :
    Checked s d (sources.HighBoolean data) post err :=
  cert.weaken (fun h => sources.highBoolean_of_certifiedOnCube hLogT data
    (view.highCertifiedOnCube_of_vanishes digits hEncodes h) hEncodes hWords) fun _ _ h => h

end TraceSources

end BinaryJoltQed.Piop.Binary
