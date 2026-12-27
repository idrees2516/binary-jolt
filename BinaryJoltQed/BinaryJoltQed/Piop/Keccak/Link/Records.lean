import BinaryJoltQed.Piop.Ledger.Defs.Full.Events
import BinaryJoltQed.Verifier.Transcript.Encode

/-!
# The early Keccak record phase

Before `memory.bytecode` the verifier opens each occupied Keccak partition's record link. It
draws one challenge vector at the `KeccakRecords` site, then absorbs the prover's address value.
The vector has three linear groups. The first has two coefficients and enters relation 0. The
second has one prefix coefficient and enters relation 1. The third has one mirror coefficient
per certified chunk of the cycle pointer and enters relation 2.

## Main definitions

* `recordGroupLengths`: the lengths of the three linear groups.
* `linearBlock`: the challenge groups of a block of linear groups, as Rust pushes them.
* `recordPhaseGroups`, `recordDrawCount`: the groups of the record phase and their size.
* `recordDrawCount_eq`: the phase draws three plus the mirror count values.
* `RecordDraw`, `RecordDraw.ofValues`: the drawn values, split as Rust splits them.
* `recordPhaseEvents`: the ledger events of one partition's record phase.
-/

namespace BinaryJoltQed.Piop.Keccak.Link

open Ledger (ChallengeGroup GroupKind group)
open Ledger.Full (Partition Event)
open Verifier.Transcript (F128)

/-- **The lengths of the record phase's linear groups**: two coefficients, one prefix
coefficient, then `mirrors` mirror coefficients. Read `mirrors` as the number of certified chunks
of the cycle pointer.
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::link_group_lengths` -/
def recordGroupLengths (mirrors : ℕ) : List ℕ :=
  [2, 1, mirrors]

/-- **The challenge groups of a block of linear groups.** Group `i` is linear of the given
length and enters relation `start + i`. An empty group is left out, as `PhaseGroups::push`
leaves it out.
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::KeccakPortShape::record_phase` -/
def linearBlock : List ℕ → ℕ → List ChallengeGroup
  | [], _ => []
  | len :: rest, start => group (.linear len) start ++ linearBlock rest (start + 1)

/-- **The challenge groups of the record phase**: the three linear groups, entering relations
0, 1 and 2.
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::KeccakPortShape::record_phase` -/
def recordPhaseGroups (mirrors : ℕ) : List ChallengeGroup :=
  linearBlock (recordGroupLengths mirrors) 0

/-- **The number of values the record phase draws**: the sum of the group lengths.
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::KeccakPortShape::link_draws` -/
def recordDrawCount (mirrors : ℕ) : ℕ :=
  (recordGroupLengths mirrors).sum

/-- **The record phase draws three plus the mirror count values.** -/
theorem recordDrawCount_eq (mirrors : ℕ) : recordDrawCount mirrors = 3 + mirrors := by
  simp [recordDrawCount, recordGroupLengths]
  omega

/-- **The values of the record phase**, in draw order: the two coefficients $\rho$, the prefix
coefficient, then the mirror coefficients of the cycle pointer.
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::parse_link_draws` -/
structure RecordDraw (mirrors : ℕ) where
  /-- The two coefficients $\rho$. -/
  rho : Fin 2 → F128
  /-- The prefix coefficient. -/
  prefixCoefficient : F128
  /-- The mirror coefficients, one per certified chunk. -/
  mirror : Fin mirrors → F128

/-- **The record phase's values split into their roles.** Values 0 and 1 are $\rho$, value 2 is
the prefix coefficient, and the rest are the mirror coefficients.
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::parse_link_draws` -/
def RecordDraw.ofValues {mirrors : ℕ} (values : Fin (recordDrawCount mirrors) → F128) :
    RecordDraw mirrors where
  rho i := values ⟨i.val, by have := i.isLt; rw [recordDrawCount_eq]; omega⟩
  prefixCoefficient := values ⟨2, by rw [recordDrawCount_eq]; omega⟩
  mirror j := values ⟨3 + j.val, by have := j.isLt; rw [recordDrawCount_eq]; omega⟩

/-- **The ledger events of one partition's record phase**: the draw at the `KeccakRecords` site
under a grinding phase of minimum loss 1, then the absorbed address value.
`crates/binary-jolt-verifier/src/stages/link/keccak/framework.rs::KeccakChain::draw_records`,
`crates/binary-jolt-verifier/src/grinding/vector.rs:665`, the phase minimum -/
def recordPhaseEvents (partition : Partition) (mirrors : ℕ) : List Event :=
  Ledger.Full.draw (.keccakRecords partition) (.phase 1) (recordPhaseGroups mirrors) ++
    [.absorb (.keccakAddress partition)]

end BinaryJoltQed.Piop.Keccak.Link
