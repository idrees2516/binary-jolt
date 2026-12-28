import BinaryJoltQed.Piop.Composition.Full.Spine.Gated
import BinaryJoltQed.Piop.Integer.Proofs.Composition
import BinaryJoltQed.Piop.Router.Slots.Proofs.GatherSoundness

/-!
# The Xbigint front on the host's bundle

Under Xbigint the verifier runs the BitZ front before `spartan.outer`, where the shape has an
Xbigint arithmetic plan
(`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`, `:126` to `:139`). The
front is `verify_arithmetic_stream` (`crates/binary-jolt-verifier/src/bitz/front.rs:367`), in two
parts:

1. **The head**: the prime phase (`prime::verify_stream`, `front.rs:380`) and the integer
   argument over $\mathbb{F}_q$ (`integer_query_stream`, `front.rs:439`). It reads the committed
   bits and keeps the committed oracles. This is the library's script `Integer.bitzFrontOn`,
   which this file runs on the host's bundle in a front context with no earlier claim
   (`bundleContext`), so the head's proved soundness
   (`Integer.frontContext_bitzFront_round_by_round_sound`) is its certificate there.
2. **The tail**: the auxiliary commitment (`front.rs:451`), the terminal partials and the
   exponent forest (`front.rs::verify_exponent`), in shared ticks with the Keccak GKR when
   both run (`chains`). The tail stays an exchange given by the caller: the auxiliary commitment
   adds an oracle that the host's bundle does not hold, so the library's whole front
   (`Integer.fullBitzFront`) changes the bundle, and the shared ticks interleave Keccak layers.

## Main definitions

* `Gate.getD`: a gated value, with a default where the flag is off.
* `bundleContext`: the front's context on a configured bundle, with no earlier stage data.
* `bitzFrontExchange`: the head on a configured bundle, then the tail, as one exchange.

## Main results

* `bitzFrontHead_checked`: the head is certified on every data: if the integer equations fail
  on the committed bits, it returns a true bit query only after a bad draw.
* `bitzFrontExchange_checked`: the whole front is certified, given the tail's certificate from a
  true bit query.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full.Spine

open Interactive Interaction
open Integer (IntegerSystem PrimeSource BitQuery FrontContext IntegerEquationsHold
  bitQueryLanguage bitzFrontProtocolSpec bitzFrontRoundError)

/-- Read a gated value, with the default `d` where the flag is off. -/
def Gate.getD {X : Type} : (on : Bool) → X → Gate on X → X
  | true, _, x => x
  | false, d, _ => d

/-- **The front's context on a configured bundle.** No stage data comes before the front, the
data after it is the bit query, and no earlier claim is carried. The committed bits are read
from the bundle's data through `bits`. -/
abbrev bundleContext (O : OracleBundle) (system : IntegerSystem) (bits : O.Data → system.Bits) :
    FrontContext system where
  Stage := Unit
  StageOut := BitQuery system
  bundle := O
  bitsOf := bits
  updateOutput _ q := q
  restOf _ := ()
  pendingQuery q := q
  restOf_updateOutput _ _ := rfl
  pendingQuery_updateOutput _ _ := rfl
  carried := Set.univ

/-- **The BitZ front on a configured bundle, as an exchange.** The head runs
`Integer.bitzFrontOn` on the bits `bits` of the bundle with the prime source `source` (in the
context `bundleContext`), and returns the bit query: the prime, the points and the claims of the
integer argument. The tail `tail` then runs at that query. The head's prover messages are the
honest ones of the script, so the route reaches only the tail.
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream` -/
def bitzFrontExchange (O : OracleBundle) {R Out : Type} (system : IntegerSystem)
    (bits : O.Data → system.Bits) (source : PrimeSource) (tailSpec : OracleProtocolSpec)
    [u : Choreo.HasUniformChallenges tailSpec]
    (tail : BitQuery system → StageExchange O R Out tailSpec) :
    StageExchange O R Out
      (PFunctor.FreeM.append (bitzFrontProtocolSpec source system) fun _ => tailSpec) where
  uniform := @Choreo.HasUniformChallenges.append _ _ inferInstance fun _ => u
  protocol r :=
    ((bundleContext O system bits).bitzFront source ()).bind fun q => (tail q).protocol r
  public_eq r r' := by
    have inner : ∀ q, ((tail q).protocol r).toPublic = ((tail q).protocol r').toPublic :=
      fun q => (tail q).public_eq r r'
    simp only [Choreo.toPublic_bind, inner]

/-- **The front's head is certified on every data of the bundle.** If the integer equations do
not hold on the committed bits, the head accepts with a true bit query only after a bad draw,
at the errors of the prime phase and the integer argument. `large` asks that a fixed prime is
at least $2^D$, as the front's soundness does.
`crates/binary-jolt-verifier/src/bitz/front.rs:382` (the prime),
`crates/binary-jolt-verifier/src/bitz/front.rs:443` (the integer argument) -/
theorem bitzFrontHead_checked (O : OracleBundle) (system : IntegerSystem)
    (bits : O.Data → system.Bits) (source : PrimeSource)
    (large : ∀ prime hPrime hLarge hFits, source = .fixed prime hPrime hLarge hFits →
      2 ^ system.logBound ≤ prime) (d : O.Data) :
    Router.Slots.Checked ((bundleContext O system bits).bitzFront source ()) d
      (IntegerEquationsHold system (bits d))
      (fun q d' => (q, bits d') ∈ bitQueryLanguage system) (bitzFrontRoundError source system) :=
  Router.Slots.Checked.of_sound
    (Integer.frontContext_bitzFront_round_by_round_sound system _ source large)
    (fun h => h.2) fun _ h => ⟨Set.mem_univ _, h⟩

/-- **The front is certified, given its tail's certificate.** The head carries the integer
equations to a true bit query (`bitzFrontHead_checked`); `tailChecked` says that the tail
carries a true bit query at its input to `post`. The error is the head's, then the tail's.
`crates/binary-jolt-verifier/src/bitz/front.rs::verify_arithmetic_stream` -/
theorem bitzFrontExchange_checked (O : OracleBundle) {R Out : Type} (system : IntegerSystem)
    (bits : O.Data → system.Bits) (source : PrimeSource) (tailSpec : OracleProtocolSpec)
    [Choreo.HasUniformChallenges tailSpec]
    (tail : BitQuery system → StageExchange O R Out tailSpec)
    (large : ∀ prime hPrime hLarge hFits, source = .fixed prime hPrime hLarge hFits →
      2 ^ system.logBound ≤ prime) (r : R) (d : O.Data) {post : Out → O.Data → Prop}
    {cost : Router.Slots.Errors tailSpec}
    (tailChecked : ∀ q d', Router.Slots.Checked ((tail q).protocol r) d'
      ((q, bits d') ∈ bitQueryLanguage system) post cost) :
    Router.Slots.Checked ((bitzFrontExchange O system bits source tailSpec tail).protocol r) d
      (IntegerEquationsHold system (bits d)) post
      (combineDraw (m := fun _ => ENNReal) oracleRoles (bitzFrontProtocolSpec source system)
        (fun _ => tailSpec) (bitzFrontRoundError source system) fun _ => cost) :=
  Router.Slots.Checked.bind (bitzFrontHead_checked O system bits source large d) tailChecked

end BinaryJoltQed.Piop.Composition.Full.Spine
