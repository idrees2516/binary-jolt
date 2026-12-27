import BinaryJoltQed.Piop.Integer.Bridge.Proofs.SoundnessTree
import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.Keccak.GroupFlagsDraw

/-!
# The Keccak group-flags check, composed from the record point to the bytecode reduction

The `GroupFlags` member of the Keccak link tests that no record row sets both flags. Rust pays
for it at two draws in two stages. The router's cycle stage draws the record point `r_link`.
The bytecode stage later draws each partition's link block, whose third entry is the prefix
coefficient. The bytecode reduction, which runs inside the port stage, then checks the member's
sum.

This module composes the two draw certificates on one script. Every step between the two draws
keeps the oracle data, and none can make a false fixed statement true. So the state "the flag
product vanishes at `r_link`" passes through them at no cost.

## Main definitions

* `PortBatchTestsGroupFlags`: the run after the block draw is sound from a zero group-flags
  sum. It is unproved: no certificate of the bytecode reduction for this member exists.

## Main statements

* `groupFlagsChain_checked`: the script from the record point through the block draw is sound
  from clear flags, at $m/|F|$ for the point and $1/|F|$ for the block.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Keccak.Stages

open scoped ENNReal
open Interactive Interaction OracleComp
open BinaryJoltQed.Verifier.Transcript (F128)
open BinaryJoltQed.Piop.Router.Slots (Checked Errors)
open BinaryJoltQed.Piop.Ports (KeccakPortRecord)
open BinaryJoltQed.Piop.Reduce.Ports.Ported (KeccakFlagsClear keccakGroupFlagsSum
  groupFlagsPoint_checked groupFlagsBlock_checked)

variable {O M : OracleBundle} {A X : Type} {p q : OracleProtocolSpec}
  [Choreo.HasUniformChallenges p] [Choreo.HasUniformChallenges q]

/-- A script cannot make a false fixed statement true, so it is checked from it to itself. -/
private theorem held_checked {s : Choreo .oracle (.base O) M Unit Unit X q} {d : O.Data}
    {S : Prop} {err : Errors q} : Checked s d S (fun _ _ => S) err :=
  ⟨Integer.Bridge.HostProofs.staticTree fun _ h => h.2⟩

/-- **The bytecode reduction tests the group-flags sum.** After the link block `values` is drawn,
the rest of the run `rest values` is sound from the claim that the `GroupFlags` sum is zero.
The sum uses entry `i` of the block as its prefix coefficient and `r` as its record point.

The rest begins with the partition's address message. Then the ports phase draws the port
parameters, and the bytecode reduction runs with the early members, `GroupFlags` among them, as
its first hosted inputs. `Composition.Full.Schedule.afterBlock_testsGroupFlags`
(`Piop/Composition/Full/KeccakLink/XkeccakClaims.lean`) proves it for that rest: the address,
steps that keep the committed data, then the port batch whose Xkeccak claims are the
partitions' early members.

The Prop quantifies over `records` and `post`, and it holds only for the right choice of both.
A proof must take `records` to be the Keccak records committed in `d`, the ones the bytecode
reduction reads. For records unrelated to `d`, for example records whose sum is nonzero while
the committed flags are clear, the honest rest accepts with probability one and the Prop is
false. The verifier reads the members' record outputs only after the reduction and checks the
members against them there. A proof therefore needs `post` to include the claim that those
outputs are the evaluations of the committed records at the reduced point.

`crates/binary-jolt-verifier/src/stages/link/keccak/framework.rs::KeccakChain::draw_records`,
`:250-253` (the address), `crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`,
`:187-196` (the early inputs), `:208` (the batch, which reads the deferred outputs after its
rounds), `crates/binary-jolt-verifier/src/stages/link/keccak_port/link/members.rs:266-269`
(`members`) -/
def PortBatchTestsGroupFlags (records : List KeccakPortRecord) (m : ℕ) (r : Fin m → F128)
    {n : ℕ} (i : Fin n) (rest : (Fin n → F128) → Choreo .oracle (.base O) M Unit Unit A p)
    (d : O.Data) (post : A → M.Data → Prop)
    (err : Errors (OracleProtocolSpec.challenge (Fin n → F128) p)) : Prop :=
  ∀ values, Checked (rest values) d (keccakGroupFlagsSum records m (values i) r = 0) post
    (errChild oracleRoles err values)

/-- **The group-flags check from the record point to the bytecode reduction.** The verifier draws
the record point `r`, runs `between r`, draws the link block, and runs the rest. Suppose the
rest tests the group-flags sum. Then the whole is sound from clear flags. The error is
$m/|F|$ at the point, nothing between, and $1/|F|$ at the block.

How to read it: the script's error `err` charges the point at its root. Below the point it is
`middle` on the steps between, then `block` on the block and the rest (`split`).

Why each premise is there:
* `keeps`: the steps between return the oracle data they start from. They are the rest of the
  cycle stage, the read stage and the native bytecode draws.
* `split`: the error below the point is that of the steps between, then that of the block.
* `pointPrice`, `blockPrice`: the two draws' errors, as in `groupFlagsPoint_checked` and
  `groupFlagsBlock_checked`.
* `tests`: the bytecode reduction checks the member, for each point and each output between.

`crates/binary-jolt-verifier/src/stages/router/cycles/ports.rs:202` (`draw_flag`, `r_link`),
`crates/binary-jolt-verifier/src/stages/link/keccak_port/link.rs::KeccakPortShape::draw_link` -/
theorem groupFlagsChain_checked (records : List KeccakPortRecord) (m : ℕ) {n : ℕ} (i : Fin n)
    {between : (Fin m → F128) → Choreo .oracle (.base O) O Unit Unit X q}
    {rest : (Fin m → F128) → X → (Fin n → F128) → Choreo .oracle (.base O) M Unit Unit A p}
    {d : O.Data} {post : A → M.Data → Prop}
    {err : Errors (OracleProtocolSpec.challenge (Fin m → F128)
      (PFunctor.FreeM.append q fun _ => OracleProtocolSpec.challenge (Fin n → F128) p))}
    {middle : Errors q} {block : Errors (OracleProtocolSpec.challenge (Fin n → F128) p)}
    (keeps : ∀ r tr, ((between r).eval d tr).2.2 = d)
    (split : ∀ r, errChild oracleRoles err r =
      combineDraw (m := fun _ => ℝ≥0∞) oracleRoles q
        (fun _ => OracleProtocolSpec.challenge (Fin n → F128) p) middle fun _ => block)
    (pointPrice : (m : ℝ≥0∞) / (Fintype.card F128 : ℝ≥0∞) ≤ err ⟨.inl ⟨⟩, rfl⟩)
    (blockPrice : (Fintype.card F128 : ℝ≥0∞)⁻¹ ≤ block ⟨.inl ⟨⟩, rfl⟩)
    (tests : ∀ r x, PortBatchTestsGroupFlags records m r i (rest r x) d post block) :
    Checked (.challenge (Fin m → F128) fun r =>
        (between r).bind fun x => .challenge (Fin n → F128) (rest r x))
      d (KeccakFlagsClear records m) post err := by
  refine groupFlagsPoint_checked records m pointPrice fun r => ?_
  rw [split r]
  refine Checked.bind_of_accepts held_checked fun tr _ => ?_
  rw [keeps r tr]
  exact groupFlagsBlock_checked records m r i blockPrice (tests r _)

end BinaryJoltQed.Piop.Keccak.Stages
