import BinaryJoltQed.Piop.Integer.Proofs.Composition

/-!
# The BitZ front's head hands the committed oracles on unchanged

The head of the BitZ front, the prime phase and the integer argument over $\mathbb{F}_q$, reads
the committed bits only through the openings that later stages discharge
(`crates/binary-jolt-verifier/src/bitz/front.rs:382` to `:390`). As a script, every step outputs
the oracles it received. This file states that property for any script and proves it for the
head in every stage context.

## Main definitions

* `KeepsData`: on every data and transcript, a script ends with the data it started from.

## Main statements

* `KeepsData.bind`: two scripts in sequence keep the data when each does.
* `FrontContext.bitzFront_keepsData`: the head keeps the configured oracles.
-/

namespace BinaryJoltQed.Piop.Integer

open Interactive Interaction

/-- **A script keeps its oracle data**: on every data and transcript, the run ends with the data
it started from. -/
def KeepsData {B : OracleBundle} {S : Type} {p : OracleProtocolSpec}
    (s : Choreo .oracle (.base B) B Unit Unit S p) : Prop :=
  ∀ d tr, (s.eval d tr).2.2 = d

variable {B : OracleBundle}

/-- Two scripts in sequence keep the data when each does. -/
theorem KeepsData.bind {X Y : Type} {p q : OracleProtocolSpec}
    {s : Choreo .oracle (.base B) B Unit Unit X p}
    {k : X → Choreo .oracle (.base B) B Unit Unit Y q} (hs : KeepsData s)
    (hk : ∀ x, KeepsData (k x)) : KeepsData (s.bind k) := fun d tr => by
  rw [← Generic.Transcript.append_split p (fun _ => q) tr, Choreo.eval_bind]
  exact (hk _ _ _).trans (hs d _)

/-- **The BitZ front's head keeps the configured oracles**, in every stage context and from
every stage data: the prime phase and the integer argument output the oracles they received.
`crates/binary-jolt-verifier/src/bitz/front.rs:382` (the prime),
`crates/binary-jolt-verifier/src/bitz/front.rs:443` (the integer argument) -/
theorem FrontContext.bitzFront_keepsData {system : IntegerSystem} (context : FrontContext system)
    (source : PrimeSource) (stage : context.Stage) :
    KeepsData (context.bitzFront source stage) := fun d tr =>
  (frontContext_bitzFront_preserves system context source stage d tr).1

end BinaryJoltQed.Piop.Integer
