import BinaryJoltQed.Piop.Router.Slots.Proofs.GatherSoundness

/-!
# The cumulative chain of soundness blocks

Soundness of a verifier splits into blocks. Each block certifies one claim about the committed
data. A block may assume the claims of earlier blocks. The verifier then has to reject only the
data on which those claims hold and its own claim fails.

All blocks run on the same verifier at the same per-challenge error. They therefore combine by a
case split on the first failing claim. The combination has the same error as each block. There
is no union bound over the blocks.

This module is generic. It fixes an arbitrary family of verifiers, one per public input, an
arbitrary oracle bundle and an arbitrary error at each challenge node. The epoch-1 reserved
certificates (`ReservedExtraction.Block`) and the full verifier's certificates are instances.

## Main definitions

* `ClaimCertificate` states that the verifier rejects data breaking a claim, except after a bad
  challenge.
* `Block` is a certificate for one claim under a premise.
* `AllHold` is the conjunction of the claims of a list of blocks.
* `BlockChain` states that every block's premise follows from the claims of the earlier blocks.

`Proofs/BlockChain.lean` proves that a chain gives one certificate for all its claims.
`Proofs/ReservedInstance.lean` shows that the epoch-1 reserved certificates are an instance.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Composition.Full

open Interactive Interaction
open Router.Slots (Checked Errors)

variable {I : Type*} {O M : OracleBundle} {A : Type} {p : OracleProtocolSpec}
  [Choreo.HasUniformChallenges p]

/-- **A soundness certificate for one claim.** Take any public input and any committed data. If
the data breaks `claim`, the verifier rejects, except after a bad challenge. The bad challenges
at each node have probability at most `err` of that node.

Read `Checked` as a round-by-round soundness tree for one input. Its initial test is `claim`.
Its output test is trivial: only the verifier's own checks must pass. `verifier i` is the
verifier on the public input `i`. All inputs share one error table, so certificates combine
without loss. -/
def ClaimCertificate (verifier : I → Choreo .oracle (.base O) M Unit Unit A p) (err : Errors p)
    (claim : I → O.Data → Prop) : Prop :=
  ∀ (i : I) (d : O.Data), Checked (verifier i) d (claim i d) (fun _ _ => True) err

/-- **A soundness block.** It certifies `claim` on every input and data where `premise` holds.
The verifier rejects data on which `premise` holds and `claim` fails, except after a bad
challenge.

The premise lets a block rely on facts that other blocks certify. A chain of blocks
(`BlockChain`) checks that the premises only use earlier claims. -/
structure Block (verifier : I → Choreo .oracle (.base O) M Unit Unit A p) (err : Errors p) where
  /-- What the block assumes about the input and the data. -/
  premise : I → O.Data → Prop
  /-- What the block certifies about the input and the data. -/
  claim : I → O.Data → Prop
  /-- The certificate for `claim` wherever `premise` holds. -/
  sound : ClaimCertificate verifier err fun i d => premise i d → claim i d

variable {verifier : I → Choreo .oracle (.base O) M Unit Unit A p} {err : Errors p}

/-- **Every claim of a list of blocks holds** on the input `i` and the data `d`. On the empty
list this is `True`. -/
def AllHold (blocks : List (Block verifier err)) (i : I) (d : O.Data) : Prop :=
  ∀ b ∈ blocks, b.claim i d

/-- **An ordered chain of blocks.** The list is a chain when each block's premise follows from
the claims of the blocks before it. The first block's premise must therefore always hold.

Read the constructors as building the list from its first block to its last. `snoc` appends the
block `b` to a chain. Its premise `premise_of` asks that the claims of the chain so far imply
the premise of `b`. This rules out circular reasoning between blocks. -/
inductive BlockChain : List (Block verifier err) → Prop
  /-- The empty list is a chain. -/
  | nil : BlockChain []
  /-- A chain followed by a block whose premise follows from the chain's claims. -/
  | snoc {blocks : List (Block verifier err)} (b : Block verifier err) :
      BlockChain blocks → (∀ i d, AllHold blocks i d → b.premise i d) →
      BlockChain (blocks ++ [b])

end BinaryJoltQed.Piop.Composition.Full
