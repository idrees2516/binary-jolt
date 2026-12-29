import BinaryJoltQed.Piop.Composition.Full.Defs.Schedule.Inputs.Arithmetic
import BinaryJoltQed.Piop.Openings.Defs.Auxiliary

/-!
# The committed oracles after the BitZ front, as a function of the shape

After the prime and the bit query, the BitZ front of a plan with more than one exponent level
commits the auxiliary payload (`crates/binary-jolt-verifier/src/bitz/front.rs:463`,
`auxiliary::commit_stream`, which returns `None` without an auxiliary source). Every later stage
reads the host's oracles joined with that payload. This file gives that bundle as a function of
the shape alone, so that every stage after the front can be typed at it with no cast.

The payload's size comes from the ledger's `auxiliaryVariables` of the front's plan: the M
plan, or the joint plan under Xbigint read in the M form. It has $2^n$ bits with $n$ that
dimension, and a query is a point of $n$ coordinates at which the verifier opens the
multilinear extension of the whole payload. On a plan whose exponent schedule is recovered this
is the schedule's payload, with the same interface (`Proofs/PostFront.lean`).

## Main definitions

* `Shape.frontPlan`: the BitZ plan of the shape's front, in the M form.
* `Shape.frontSchedule`: the exponent schedule that Rust pins from that plan.
* `Shape.auxiliaryLog`: the dimension of the auxiliary payload, absent for one level.
* `payloadBundle`, `auxiliaryBundle`, `Shape.auxBundle`: the payload's oracles, or none.
* `PostFront`: the host's oracles joined with the shape's payload oracles.
* `PostFront.strip`, `PostFront.noPayload`: the map back to the host's oracles, and the map
  from them when the shape has no payload.
* `slotPoint`, `slotTable`: a query of the auxiliary opening's slot as a point of the whole
  payload, and the payload as the slot's table of partials.
-/

noncomputable section

namespace BinaryJoltQed.Spec.Full.Epoch1

open Interactive
open Piop.Integer (ExponentSchedule multilinearAt bitValue)
open Piop.Integer.Records (auxiliaryPartialBits)
open Verifier.Transcript (F128)

/-- **The BitZ plan of the shape's front, in the M form.** Under Xbigint the front is the joint
front, whose plan is read in the M form (`Full.JointPlan.toBitzPlan`). Otherwise it is the M
front's plan. None when the shape has no front.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body` -/
def Shape.frontPlan (s : Shape) : Option Spec.BitzPlan :=
  if s.configuration.xbigint then s.plan.map (·.toBitzPlan) else s.mPlan

/-- **The exponent schedule that Rust pins from the front's plan**, with its input bit count.
None when the shape has no front or the plan's levels do not form a schedule.
`crates/binary-jolt-verifier/src/bitz/prepared.rs::PinnedArithmetic::from_layout` -/
def Shape.frontSchedule (s : Shape) : Option (Σ n, ExponentSchedule n) :=
  s.frontPlan.bind fun plan => plan.toExponentSchedule.map fun schedule => ⟨plan.logBits, schedule⟩

/-- **The dimension of the auxiliary payload**: the ledger's `auxiliaryVariables` of the front's
plan. None when the shape has no front or the plan has one level.
`crates/binary-jolt-verifier/src/bitz/plan/geometry.rs::aux_log_capacity` -/
def Shape.auxiliaryLog (s : Shape) : Option ℕ :=
  s.frontPlan.bind Piop.Ledger.auxiliaryVariables

/-- **The opening of a payload of $2^n$ bits**: a query is a point of $n$ coordinates, and the
answer is the multilinear extension of the whole payload there, its unused tail included. This
is `ExponentSchedule.auxiliaryInterface` at the dimension `n`.
`crates/binary-jolt-verifier/src/bitz/auxiliary/mod.rs::AuxSource::variables` -/
@[reducible]
def payloadInterface (n : ℕ) : OracleInterface (Fin (2 ^ n) → Bool) where
  Query := Fin n → BF128Ghash.ConcreteBF128Ghash
  spec := (Fin n → BF128Ghash.ConcreteBF128Ghash) →ₒ BF128Ghash.ConcreteBF128Ghash
  answer payload point := multilinearAt point fun index => bitValue (payload index)

/-- **The oracles of a payload of $2^n$ bits.** -/
@[reducible]
def payloadBundle (n : ℕ) : OracleBundle :=
  OracleBundle.of (Fin (2 ^ n) → Bool) (payloadInterface n)

/-- **The payload's oracles at an optional dimension**: none without a payload. -/
def auxiliaryBundle : Option ℕ → OracleBundle
  | none => OracleBundle.empty
  | some n => payloadBundle n

/-- **The auxiliary payload's oracles of the shape**, the empty bundle when its front commits no
payload. `crates/binary-jolt-verifier/src/bitz/auxiliary/mod.rs::commit_stream` -/
abbrev Shape.auxBundle (s : Shape) : OracleBundle :=
  auxiliaryBundle s.auxiliaryLog

/-- **The committed oracles after the front**: the host's oracles `B` joined with the shape's
auxiliary payload. Every stage after the front reads them.
`crates/binary-jolt-verifier/src/bitz/front.rs:463` (the auxiliary commitment) -/
abbrev PostFront (B : OracleBundle) (s : Shape) : OracleBundle :=
  B.sum s.auxBundle

/-- **The point of the whole payload that a slot query reads.** The auxiliary opening's slot
query `(b, u)` asks for the partial at low index `b` and high point `u`. It is the payload's
multilinear extension at the point whose low seven coordinates are the bits of `b` and whose
other coordinates are `u`.
`crates/binary-jolt-verifier/src/bitz/auxiliary/reduce.rs::AuxDraw::terminal_in` -/
def slotPoint {n : ℕ} (query : Fin (2 ^ auxiliaryPartialBits) × (Fin (n - 7) → F128)) :
    Fin n → F128 := fun k =>
  if low : k.val < 7 then (if query.1.val.testBit k.val then 1 else 0)
  else query.2 ⟨k.val - 7, by have := k.isLt; omega⟩

/-- The low index and the high index of a payload bit fit the payload of $2^n$ bits. -/
theorem slotIndex_lt {n : ℕ} (le : 7 ≤ n) (low : Fin (2 ^ auxiliaryPartialBits))
    (high : Fin (2 ^ (n - 7))) : low.val + 128 * high.val < 2 ^ n := by
  have split : 2 ^ n = 128 * 2 ^ (n - 7) := by
    rw [show (128 : ℕ) = 2 ^ 7 from rfl, ← pow_add, Nat.add_sub_cancel' le]
  have lowLt : low.val < 128 := low.isLt
  have highLt := high.isLt
  rw [split]
  omega

/-- **The payload as the slot's table of partials.** The bit at low index `b` and high index
`z` is payload bit `b + 128 z`: the low seven bits of a payload index pick the partial.
`crates/binary-jolt-verifier/src/bitz/auxiliary/reduce.rs::AuxDraw::terminal_in` -/
def slotTable {n : ℕ} (le : 7 ≤ n) (payload : Fin (2 ^ n) → Bool) :
    (Piop.Openings.auxiliarySlot (n - 7)).X := fun low high =>
  payload ⟨low.val + 128 * high.val, slotIndex_lt le low high⟩

namespace PostFront

/-- **The host's oracles inside the post-front oracles.** A stage that does not read the payload
runs over the post-front oracles along this map. -/
def strip (B : OracleBundle) (s : Shape) : OracleMap (PostFront B s) B :=
  OracleMap.fst B s.auxBundle

/-- The host's oracles with the empty payload, at an optional dimension that is absent. -/
def noPayloadAt (B : OracleBundle) : (o : Option ℕ) → o = none →
    OracleMap B (B.sum (auxiliaryBundle o))
  | none, _ => OracleMap.pair (OracleMap.id B) (OracleMap.toEmpty B)

/-- **The post-front oracles of a shape with no payload**, read from the host's oracles: the
payload part is empty. A shape whose front commits no payload hands over along this map. -/
def noPayload (B : OracleBundle) (s : Shape) (absent : s.auxiliaryLog = none) :
    OracleMap B (PostFront B s) :=
  noPayloadAt B s.auxiliaryLog absent

/-- The host's part of the data that `noPayloadAt` gives is the host's data. -/
theorem noPayloadAt_fst (B : OracleBundle) :
    ∀ (o : Option ℕ) (absent : o = none) (d : B.Data), ((noPayloadAt B o absent).f d).1 = d
  | .none, _, _ => rfl

/-- Without a payload, stripping the empty payload gives back the host's data. -/
theorem strip_noPayload (B : OracleBundle) (s : Shape) (absent : s.auxiliaryLog = none)
    (d : B.Data) : (strip B s).f ((noPayload B s absent).f d) = d :=
  noPayloadAt_fst B s.auxiliaryLog absent d

end PostFront

end BinaryJoltQed.Spec.Full.Epoch1
