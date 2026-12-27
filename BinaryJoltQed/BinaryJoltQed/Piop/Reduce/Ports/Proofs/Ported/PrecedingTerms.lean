import BinaryJoltQed.Piop.Reduce.Ports.Proofs.Ported.CrossingBatch
import BinaryJoltQed.Piop.Integer.Bridge.Proofs.Record
import BinaryJoltQed.Piop.Binary.Proofs.RecordMember
import BinaryJoltQed.Piop.Bigint.Proofs.Terminal

/-!
# The record members before the port families agree

The port members close the host of `memory.bytecode`. Rust lists the host's members in this
order (`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify`):
1. the early Keccak link members, when the program calls Keccak;
2. the integer record member, at most one;
3. one binary record member per binary product group;
4. one Xbigint record member per class;
5. the port members, family by family.

So the earlier claims of a port batch are the members of items 1 to 4. The record members of
items 2 to 4 read only their own outputs at their terminals. Such a claim agrees in any batch,
whatever the other members send (`claimTermAgrees_of_own`). When every earlier claim is such a
record member, `PrecedingTermsAgree` follows from one law per claim (`precedingTermsAgree_of_own`).

The early Keccak link members of item 1 do not have this law. Four of the five members of a
partition send no outputs. Their terminals read the flag values that the partition's
`GroupFlags` member sends. So they agree only when that block is honest. In the bytecode host
it is, and `precedingTermsAgree_of_early` in `Proofs/Ported/Link/Early.lean` covers that case.

This file proves the law for the integer, binary and Xbigint record members. The Xbigint law
uses the degree bound of its summand, `Bigint.RecordReduction.degreeOf_summand_le`.

## Main definitions

* `OwnTerminalLaw`: a claim's terminal is its summand whenever its own outputs are honest.

## Main statements

* `precedingTermsAgree_of_own`: `PrecedingTermsAgree` from the law of each earlier claim.
* `integerRecord_ownTerminalLaw`, `binaryRecord_ownTerminalLaw`, `bigintRecord_ownTerminalLaw`:
  the law for each record member.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Reduce.Ports.Ported

open Interactive Verifier.Transcript MvPolynomial
open BinaryJoltQed.Piop.Ports (PortId)
open BinaryJoltQed.Piop.Hosted (HostView)
open General

variable {O : OracleBundle} {S : Type}

/-- **A claim's terminal reads only its own outputs.** At every view of the host whose own
outputs are the honest ones, the terminal is the summand at the claim's point. A claim that
defers has no terminal, so it meets the law vacuously.

Read `host` as any view of the host. Only its point and own outputs are fixed. The host point,
native values and other members' outputs are arbitrary. -/
def OwnTerminalLaw (c : HostedClaim O) : Prop :=
  c.shape.defers = false →
    ∀ data (host : HostView c.shape.windowLength c.shape.outputCount),
      host.ownOutputs = c.member.outputs data host.windowPoint →
      c.member.expectedFinalClaim host = eval host.windowPoint (c.member.summand data)

/-- **A claim with the own-terminal law agrees in any batch.** Its terminal ignores the native
values and the other members' blocks. -/
theorem claimTermAgrees_of_own {c : HostedClaim O} (law : OwnTerminalLaw c) (data : O.Data)
    {n : ℕ} (point : Fin n → F128) (nativeValues : List F128) (blocks : List (List F128)) :
    ClaimTermAgrees data point nativeValues blocks c :=
  fun defers => law defers data _ rfl

/-- **The earlier claims agree when each has the own-terminal law.** It applies when no earlier
claim is an early Keccak link member; otherwise use `precedingTermsAgree_of_early`.

Why the premise is there: `laws` gives each earlier claim's law, from its member's terminal
theorem.

`crates/binary-jolt-verifier/src/verifier/memory/stream.rs::verify` -/
theorem precedingTermsAgree_of_own (contracts : PortId → PortFamilyContract O S)
    (ids : List PortId) {shape : Hosted.NativeShape} (native : Hosted.NativePart O shape)
    (preceding : List (HostedClaim O)) (statement : S)
    (laws : ∀ c ∈ preceding, OwnTerminalLaw c) :
    PrecedingTermsAgree contracts ids native preceding statement :=
  fun _ data point c listed => claimTermAgrees_of_own (laws c listed) data point _ _

/-- **The integer record member reads only its own outputs.** Its terminal is its summand at its
point when its opened reads are honest.

`crates/binary-jolt-verifier/src/bitz/bridge/coverage.rs:345-366` -/
theorem integerRecord_ownTerminalLaw {view : Integer.Bridge.BridgeView O}
    (certificate : Integer.Bridge.PointerCertificateView view)
    (weights : Fin view.sourceCount → Fin (2 ^ view.logRecords) →
      Fin (2 ^ Integer.Bridge.wordBits) → F128)
    (bits : Fin Integer.Bridge.wordBits → F128) (cycles : Fin view.logT → F128)
    (draws : Fin (Integer.Bridge.pointerDrawCount view certificate) → F128) (target : F128) :
    OwnTerminalLaw ⟨Integer.Bridge.recordShape view certificate,
      Integer.Bridge.recordMember view certificate weights bits cycles draws, target⟩ :=
  fun _ data host own =>
    Integer.Bridge.record_terminal view certificate weights bits cycles draws data
      host.windowPoint host rfl own

/-- **A binary record member reads only its own outputs.** Its terminal is its summand at its
point when its opened reads are honest.

`binary-jolt-verifier/src/stages/link/binary/gf.rs::RecordCheck::expected_final_claim` -/
theorem binaryRecord_ownTerminalLaw (R : Binary.RecordReduction O)
    (bitPoint : Fin Integer.Bridge.wordBits → F128) (cyclePoint writePoint : Fin R.logT → F128)
    (draws : Fin R.drawCount → F128) (target : F128) :
    OwnTerminalLaw ⟨R.shape, R.member bitPoint cyclePoint writePoint draws, target⟩ :=
  fun _ data host own =>
    R.terminal_eq data bitPoint cyclePoint writePoint draws host.windowPoint host rfl own

/-- **An Xbigint record member reads only its own outputs.**

Its summand meets the member's degree bound (`Bigint.RecordReduction.member_summand`), so the
member's degree cap never cuts it.

`binary-jolt-verifier/src/bitz/bridge/bigint_record.rs::BigintRecordReduction::terminal` -/
theorem bigintRecord_ownTerminalLaw (R : Bigint.RecordReduction O) (cycle : Fin R.logT → F128)
    (draws : Bigint.ClassDraws R) (membership : List (Bigint.MembershipTensor R.logRecords))
    (target : F128) :
    OwnTerminalLaw ⟨R.shape, R.member cycle draws membership, target⟩ := by
  intro _ data host own
  have reads : R.ReadsHold data cycle draws.mirror host.windowPoint host.ownOutputs := by
    rw [own]
    exact (R.readsHold_honestValues data cycle draws.mirror host.windowPoint).1
  exact R.terminal_eq_eval_memberSummand data cycle draws membership host.windowPoint _ reads

end BinaryJoltQed.Piop.Reduce.Ports.Ported
