import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.PlainLedger
import BinaryJoltQed.Piop.Composition.Full.Sound.PlainFirstMessage
import BinaryJoltQed.Piop.Composition.Proofs.Honest.Epoch1.Encoding

/-!
# Today's protocol as full protocol parts

The epoch-1 protocol is the full configuration with Zbc, Xgf128, Xkeccak and Xbigint off; M and
Zicclsm may be on. This file writes it as a value of `FullProtocolParts`. At a plain shape
(`Schedule.PlainShape`: add-on mask 0 to 3, a public program, no advice) its verifier after the
witness message is the epoch-1 verifier after the sheet message, read at the epoch-1 instance of
the statement (`plainParts_remainingAt`).

The statement map `toEpoch1` is a parameter: at each shape it is either a map from full public
statements to epoch-1 instances or `none`.

## The span map

The epoch-1 verifier draws the member coefficients of the cycle reduction as one challenge, and
Rust draws them with no prover message between the native coefficients and the family
coefficients (`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs:301`, `:306-317`,
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs:124-131`). The epoch-1 errors
price the `k`-th priced draw of a path at row `k` of the compressed ledger, and that ledger lists
the native row at the position of the joint challenge: the number of rows before the cycle
reduction. So the joint challenge is the priced draw at that position on every path.

The span map `jointSpanFrom 0 J k` gives the priced draw at position `J` the `k` rows of the joint
draw and every other priced draw one row. With `J` the number of full ledger rows before the cycle
reduction and `k` the rows of the joint draw (`reductionLeadEvents`: the native row and one row
per family group with a claim), it is the joint span of the cycle reduction on the whole wire.

## Main definitions

* `jointSpanFrom`: `k` rows for the priced draw at position `J`, one row for each other one.
* `PlainRoute`: the prover's route, the M record pointers and the crossing route.
* `routedTodayBatches`: today's batches at the route of the input.
* `silentBatches`: the verifier at a shape with no statement map.
* `plainParts`: today's protocol as full protocol parts.

## Main results

* `plainParts_pull`: at every route the parts' batches are today's at that route.
* `plainParts_remainingAt`: at a plain shape the parts' verifier after the witness message at a
  route is `plainRemaining` at that route.
* `plainParts_wire`: at a plain shape the parts' wire is the epoch-1 wire after the sheet message.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction PFunctor
open Spec.Full.Epoch1 (Shape LedgerInputParts)
open Schedule
open BinaryJoltQed.Piop.Composition.Epoch1

/-- **The priced draw at position `J` takes `k` rows; every other priced draw takes one.** The
position of a node is `base` plus the number of priced draws above it (`challengeIndex`). Prover
messages and single-valued challenges take no row. At `base = 0` and `J` the position of the
joint draw, this is the joint span of the cycle reduction on the whole wire.
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::draw_family`, `:301` (the native
draw), `:306-317` (the family call), `:371` (`verify_in`: the native draw with no family),
`crates/binary-jolt-verifier/src/stages/reduce/cycles/family/hosted.rs:124-131`
(the family draws) -/
def jointSpanFrom (base J k : ℕ) (p : OracleProtocolSpec) : SpanMap p := fun n =>
  if unitSpan oracleRoles p n = 1 ∧ base + challengeIndex oracleRoles p n = J then k
  else unitSpan oracleRoles p n

/-- Ledger parts with no Keccak partition, no Keccak port claim and no Xbigint record. A plain
shape reads none of them: its full ledger is the epoch-1 ledger for every parts
(`PlainLedger.schedule_eq`). -/
def plainLedgerParts : LedgerInputParts where
  keccakEarlyMembers _ := []
  keccakPort _ := ⟨0, 0, [], [], false, false⟩
  keccakPortClaims := 0
  bigint := ⟨fun _ => [], fun _ => ⟨0, 0, [], [], false, false⟩, 0, 0⟩

/-- **The prover's hidden route at a plain shape**: the M record pointers `π` and the crossing
route `ρ` of the epoch-1 script `PublicVerifier.run π ρ`. Rust's verifier reads neither: the
pointers are the cycles of the records that the prover commits, and the verifier meets them only
as committed data in the proof stream. The prover computes them from its records.
`crates/binary-jolt-prover/src/bitz/bridge/committed.rs::unified_pointers`,
`crates/binary-jolt-prover/src/bitz/bridge/straddle.rs::Run::cycles` -/
abbrev PlainRoute : Type :=
  (ℕ → ℕ) × UnreservedVerifier.Route

/-- **The public default route**: the zero record pointers and the zero crossing route, at which
the epoch-1 verifier `binaryJolt` runs. -/
def PlainRoute.default : PlainRoute :=
  (fun _ => 0, UnreservedVerifier.zeroRoute)

/-- **The honest route of the sheets**: the M pointers and the crossing route that the epoch-1
prover `binaryJoltProver` reads from its sheets at the instance `i`.
`crates/binary-jolt-prover/src/bitz/bridge/committed.rs::unified_pointers`,
`crates/binary-jolt-prover/src/bitz/bridge/straddle.rs::Run::cycles` -/
def PlainRoute.honest {c : Spec.Epoch1.Shape} (i : Spec.Epoch1.Instance c) (w : c.Sheets) :
    PlainRoute :=
  (honestPointer i w, Epoch1.honestRoute i w)

/-- **Today's verifier as host batches that read the route.** At the lane cursor `cursor` of the
prime phase, the route `r` and the epoch-1 instance `i` it is `todayBatches` at `cursor`, the
pointers `r.1` and the crossing route `r.2` (`routedTodayBatches_comap`). Every host stage is the
empty step. -/
def routedTodayBatches (s : Shape) (cursor : Integer.LaneCursor) :
    HostBatches (PlainRoute × Spec.Epoch1.Instance s.core) (committedBundle s) Unit where
  start _ := ()
  bytecode := .plain Step.pass
  step _ := Step.pass
  closeWire := PublicVerifier.rest s.core
  closeUniform := PublicVerifier.restUniform s.core
  close x _ := (PublicVerifier.remaining cursor x.1.1 x.1.2 x.2).mapBundle
    (c' := .base (committedBundle s)) (sheetMap s)

/-- At a fixed route the routed batches are today's batches at that route's values. -/
theorem routedTodayBatches_comap (s : Shape) (cursor : Integer.LaneCursor) (r : PlainRoute) :
    (routedTodayBatches s cursor).comap (fun i => (r, i)) = todayBatches s cursor r.1 r.2 :=
  rfl

/-- **The verifier at a shape with no statement map**: every stage is the empty step and the
closing script has no move. The plain parts run it where they have no epoch-1 instance to read,
and no theorem about them is stated there. -/
def silentBatches (s : Shape) :
    HostBatches (PlainRoute × PublicStatement s) (committedBundle s) Unit where
  start _ := ()
  bytecode := .plain Step.pass
  step _ := Step.pass
  closeWire := .done
  closeUniform := Choreo.HasUniformChallenges.done
  close _ _ := Choreo.done () (OracleMap.toEmpty _)

/-- **Today's protocol as full protocol parts**, along the statement map `toEpoch1`. At a shape
`s` the map is either `some f`, which sends each full public statement at `s` to its epoch-1
instance, or `none`. A total map cannot exist: outside today's scope the epoch-1 instances of
`s.core` form an empty type (the field `scope`), while the full statements need not.

* The route is epoch 1's (`PlainRoute`): the M record pointers and the crossing route. The
  verifier runs at the public defaults (`π = 0` and the zero crossing route). Where the map is
  `some f`, the honest prover reads both from its sheets at `f x`, as `binaryJoltProver` does.
  There is no carried value: `Carried` is `Unit`.
* Where the map is `some f`, the host batches at the route `r` are `todayBatches` at the lane
  cursor `cursor` of the prime phase and at `r`, read along `f` (`routedTodayBatches`): every
  host stage is empty and the closing script is the epoch-1 verifier after the sheet message at
  `f x`. Where it is `none`, the batches are `silentBatches`.
* Every extension stage is the empty step. At a plain shape none runs.
* The span map gives the joint draw of the cycle reduction its native row and one row per family
  group with a claim, and every other priced draw one row (`jointSpanFrom`).
* The honest sheets encode the run at the epoch-1 instance (`encodeSheets`).
* The ledger parts are empty (`plainLedgerParts`); a plain shape reads none of them.

At a shape that is not plain the instance says nothing: the add-ons' stages are empty steps and
the ledger parts are not Rust's there.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
def plainParts
    (toEpoch1 : ∀ s : Shape, Option (PublicStatement s → Spec.Epoch1.Instance s.core))
    (cursor : Integer.LaneCursor) : FullProtocolParts where
  Route _ := PlainRoute
  defaultRoute _ := PlainRoute.default
  honestRoute s x w := match toEpoch1 s with
    | some f => PlainRoute.honest (f x.1) (encodeSheets (f x.1) w.1)
    | none => PlainRoute.default
  Carried _ := Unit
  batches s := match toEpoch1 s with
    | some f => (routedTodayBatches s cursor).comap fun x => (x.1, f x.2)
    | none => silentBatches s
  extensions _ _ := Step.pass
  wireSpan s := jointSpanFrom 0
    (ledgerNodes (PlainLedger.fullBeforeReduction
      (s.ledgerShape (s.ledgerInputs plainLedgerParts)))).length
    (ledgerNodes (reductionLeadEvents
      (s.ledgerShape (s.ledgerInputs plainLedgerParts)))).length _
  sheets s x w := match toEpoch1 s with
    | some f => encodeSheets (f x.1) w.1
    | none => fun _ _ _ => false
  ledgerParts _ := plainLedgerParts

variable (toEpoch1 : ∀ s : Shape, Option (PublicStatement s → Spec.Epoch1.Instance s.core))
  (cursor : Integer.LaneCursor) {s : Shape} {f : PublicStatement s → Spec.Epoch1.Instance s.core}

/-- Where the map is `some f`, the parts' host batches are the routed batches read along `f`. -/
theorem plainParts_batches (hs : toEpoch1 s = some f) :
    (plainParts toEpoch1 cursor).batches s =
      (routedTodayBatches s cursor).comap fun x => (x.1, f x.2) := by
  simp only [plainParts, hs]

/-- **At every route the parts' host batches are today's read along `f`**, at that route's
pointers and crossing route, where the map is `some f`. -/
theorem plainParts_pull (hs : toEpoch1 s = some f) (r : PlainRoute) :
    ((plainParts toEpoch1 cursor).batches s).comap (fun x => (r, x)) =
      (todayBatches s cursor r.1 r.2).comap f := by
  rw [plainParts_batches toEpoch1 cursor hs]
  rfl

/-- Where the map is `some f`, the honest route reads the pointers and the crossing route from the
honest sheets at `f x`. -/
theorem plainParts_honestRoute (hs : toEpoch1 s = some f)
    (x : PublicStatement s × (programBundle s).Data) (w : Spec.Full.Epoch1.Witness s) :
    (plainParts toEpoch1 cursor).honestRoute s x w =
      PlainRoute.honest (f x.1) (encodeSheets (f x.1) w.1) := by
  simp only [plainParts, hs]

/-- **At a plain shape the parts' verifier after the witness message at the route `r` is
today's** at the pointers `r.1` and the crossing route `r.2`, where the map is `some f`. It runs
the epoch-1 verifier after the sheet message at `f x` and reads the sheets of the witness message
(`plainRemaining`). The verifier runs at the default route, the public defaults.
`crates/binary-jolt-verifier/src/verifier.rs::verify_body` -/
theorem plainParts_remainingAt (plain : PlainShape s) (hs : toEpoch1 s = some f)
    (r : PlainRoute) :
    HEq ((plainParts toEpoch1 cursor).remainingAt s r) (plainRemaining f cursor r.1 r.2) :=
  remainingAt_eq_plainRemaining f _ _ _ plain (plainParts toEpoch1 cursor) rfl r
    (heq_of_eq (plainParts_pull toEpoch1 cursor hs r))

/-- **At a plain shape the parts' wire is the epoch-1 wire after the sheet message, with the
epoch-1 draws**, where the map is `some f`. -/
theorem plainParts_wire_uniform (plain : PlainShape s) (hs : toEpoch1 s = some f) :
    (plainParts toEpoch1 cursor).wire s = PublicVerifier.rest s.core ∧
      HEq (fullWireUniform s.derivedFacts s ((plainParts toEpoch1 cursor).batches s)
        ((plainParts toEpoch1 cursor).extensions s)) (PublicVerifier.restUniform s.core) :=
  fullWire_today_comap f _ _ _ plain s.derivedFacts rfl _ _ (fun x => (PlainRoute.default, x))
    (heq_of_eq (plainParts_pull toEpoch1 cursor hs PlainRoute.default))

/-- **At a plain shape the parts' wire is the epoch-1 wire after the sheet message**, where the
map is `some f`. -/
theorem plainParts_wire (plain : PlainShape s) (hs : toEpoch1 s = some f) :
    (plainParts toEpoch1 cursor).wire s = PublicVerifier.rest s.core :=
  (plainParts_wire_uniform toEpoch1 cursor plain hs).1

end BinaryJoltQed.Piop.Composition.Full
