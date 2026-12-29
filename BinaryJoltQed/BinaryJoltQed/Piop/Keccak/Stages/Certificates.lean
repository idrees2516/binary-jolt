/-!
# The Xkeccak verifier stages in Rust's order, and their certificates

This module lists every verifier stage of the Xkeccak add-on in the order Rust runs it. For each
stage it names the Lean certificate, if one exists. It shows how far the add-on is from one
`Checked` certificate of its whole verifier, the input of `ExtensionProof.sound_of_checked`.

All Rust paths are under `crates/`. Verifier paths omit `crates/binary-jolt-verifier/src/`.

## The stages in Rust's order

**Front, before `spartan.outer`** (`verifier/commitments/stream.rs:173-181`, in `read_body`).
Without shared ticks, `KeccakChain::verify_native_stream` runs stages 1 to 4
(`stages/link/keccak/framework.rs::KeccakChain::verify_native_stream`). Then
`KeccakChain::register_ram` runs stage 5
(`stages/link/keccak/framework.rs::KeccakChain::register_ram`). With shared ticks, stages 1 to 4 run
inside the integer front instead (`verifier/commitments/stream.rs:120-152`, `bitz/front.rs:486`
`verify_exponent`, routing at `bitz/front.rs:537-539`, head at `bitz/front.rs:547`).

1. **Routing.** One phase draws the low instance coordinates as a double point (`KeccakLow`).
   `stages/link/keccak.rs:534` (`Routing::joint`).
2. **Statement.** The prover sends 25 output lanes and 2 flags per partition. One phase draws the
   partition coordinate (`KeccakTop`) when both partitions are occupied.
   `crates/binary-jolt-verifier/src/stages/link/keccak/stream.rs:265` (`Routing::read_statement`),
   `stages/link/keccak.rs:196` (`Routing::native_statement`).
3. **The GKR.** The head draws the initial point and absorbs the first scalar. Each of the 12
   layers absorbs and checks its product, draws the product point, runs its cubic rounds, absorbs
   and checks its terminals and draws its coefficient. The tail runs the middle and input slot
   rounds, checks the middle word and the slices, and draws the slice vector.
   `crates/binary-jolt-verifier/src/stages/link/keccak/stream.rs:221` (`verify_reduction_stream`),
   `crates/binary-jolt-keccak/src/wrapper.rs:409` (`verify_stream`),
   `binary-jolt-keccak-gkr/src/verify.rs:255` (`verify`), `:508`
   (`VerificationClaim::layer_prologue`), `:544` (`VerificationClaim::layer_term`), `:432`
   (`VerificationClaim::verify_tail`).
4. **Finish.** The prover sends the middle and input boundary targets and, with a short
   partition, the input short flags. The verifier absorbs them and checks each boundary split.
   It makes no draw.
   `crates/binary-jolt-verifier/src/stages/link/keccak/stream.rs:310` (`NativeStatement::finish`),
   `stages/link/keccak.rs:370` (`Routing::finish`), check at `stages/link/keccak.rs:468-472`.
5. **RAM gathers.** One plain draw of one coefficient per RAM endpoint, two plus one per
   partition. It registers the two RAM gathers. `stages/link/keccak.rs:131`
   (`RoutedClaims::register_ram`), `bitz/bridge/ports.rs:177` (`register_port_gathers`).

**Router.** These are host stages that carry Xkeccak terms.

6. **Slot stage.** The plain mix draws its multiplier, the gather prefix runs, and the memory
   exit reads the providers. The router's gather sum must close, which tests stage 5.
   `stages/engine.rs::verify`, `stages/engine/prefix.rs::reduce`.
7. **Cycle stage.** The link phase draws, per Keccak flag family, its port coefficients and
   then its record point `r_link` (`stages/router/cycles/ports.rs:162`,
   `PortLinks::push_groups`; `r_link` at `:203`). The port inputs are absorbed, and the cycle
   batch runs. `verifier/lanes.rs:706-708` (`RouterSession::read_cycles`).

**Memory.**

8. **Read stage.** A port family puts the protection coefficient in the `RamProtect` phase.
   `stages/memory/read/verify.rs:123` (`finish_read`), draw at `:200` (`RamProtection::draw`).
9. **Bytecode record phases.** After the native bytecode challenges, each occupied partition
   draws its link block `[ρ_0, ρ_1, prefix, mirror coefficients]` in one phase, and the prover
   sends its address, which is absorbed. The block feeds the early link members, among them
   `GroupFlags`. `stages/link/keccak_port/link.rs::KeccakPortShape::draw_link`.
   `verifier/memory/stream.rs::verify`, `:124` (`keccak_port_link`), `:130`,
   `stages/link/keccak/framework.rs::KeccakChain::draw_records`.
10. **Port reduction.** The ports phase draws the port parameters. Then the bytecode reduction
    runs with the early members first among its hosted inputs, then the integer, product and
    Xbigint records and the port families. It checks the Keccak residual against the increments
    and the early members' sums. The batch reads the early members' values after its rounds.
    `verifier/memory/stream.rs::verify`, `:179` (`prepare_ports_stream`), `:187-196` (the hosted
    inputs, early members first), `:208` (the batch).

**Cycle reduction and openings.**

11. **Family claims.** `KeccakChain::finish` hands the Keccak claims to the port join, and they
    join the cycle reduction (`verifier/reduce.rs:110`, `:122`, `:126`, `extend_keccak`). Their
    family coefficients are drawn in kind order, Keccak second.
    `stages/reduce/cycles/family/claims.rs::FamilyClaims::split_ordered`.
12. **Openings.** The Keccak claims become tensor claims of the cycle reduction. No opening
    is specific to Xkeccak.

## The certificates

A certificate here is a `Router.Slots.Checked` tree, or a round-by-round soundness statement
that `Router.Slots.Checked.of_sound` turns into one. "None" means no Lean certificate exists.

| Stage | Certificate | Start state | End state | Error |
|---|---|---|---|---|
| 1 routing | none | | | |
| 2 statement | none | | | |
| 3 GKR, alone | `Piop.Keccak.keccakGkr_rbrSound` (`Piop/Keccak/ArkLib/Sound/Reduction.lean`) | `inputLanguage params shape` | `outputLanguage shape F` | `keccakGkrRoundError` |
| 3 GKR, shared ticks | `Piop.Keccak.chains_keccak_round_by_round_sound` (`Piop/Keccak/Chains/Proofs/Paired.lean`) | `pairLanguage` at layer 0 | `pairLanguage` at the last layers | `alignedErrorRev` |
| 4 finish | `finishScript_bind_checked`, `RunsGkr.finish_checked` (below) | rest's | rest's | 0 |
| 5 RAM gathers | `Piop.Keccak.Link.ramGathers_checked` (`Piop/Keccak/Link/Proofs/RamDraw.lean`) | every RAM endpoint closes | `RamGathersClose` for the continuation | `1/q` at the draw |
| 5 RAM gathers | `Piop.Keccak.Link.baseInputs_checked` (same file) | segment 0 of the GKR start is the RAM input words | `RamGathersClose` | `1/q` at the draw |
| 6 slot stage | none for Xkeccak | | | |
| 7 cycle link | `Reduce.Ports.Ported.groupFlags_checked` (`Piop/Reduce/Ports/Proofs/Ported/Keccak/GroupFlagsDraw.lean`) | `KeccakFlagsClear` | the `GroupFlags` sum is zero | `(m + 1)/q` |
| 7 cycle link | `groupFlagsPoint_checked` (same file), the draw of `r_link` | `KeccakFlagsClear` | `KeccakFlagsVanishAt` | `m/q` |
| 7 cycle stage | `Piop.Composition.Full.Schedule.JoinSlots.joinStep_checkedAt` (`Piop/Composition/Full/Proofs/Schedule/JoinSteps.lean`), the host's `router.cycles` step, with the steps around it in `withJoinSteps_checkedAt` (same file) | the join input and `PortExitHolds` | the join output and `PortExitHolds` | its ledger rows |
| 8 read stage | none for Xkeccak | | | |
| 9 record phases | `groupFlagsBlock_checked` (`GroupFlagsDraw.lean`), the block's prefix only | `KeccakFlagsVanishAt` | the `GroupFlags` sum is zero | `1/q` |
| 10 group-flags test | `afterBlock_testsGroupFlags` (below) | sum is zero | batch output | batch |
| 10 port reduction | `Reduce.Ports.Ported.keccak_checked_residual` (`Piop/Reduce/Ports/Proofs/Ported/KeccakResidual.lean`) | the residual claim is the increment part | the caller's `post` | `drawErrors`, then `hostRbrError` |
| 11 family claims | none | | | |
| 12 openings | none for Xkeccak | | | |

Stage 4: `Piop.Keccak.Link.finishScript_bind_checked` (`Piop/Keccak/Link/Finish.lean`)
certifies the finish followed by a rest at every `CheckedSplit`, and
`Piop.Composition.Full.Spine.RunsGkr.finish_checked`
(`Piop/Composition/Full/Spine/Keccak/Gkr.lean`) puts the GKR before it. Stage 10:
`Piop.Composition.Full.Schedule.afterBlock_testsGroupFlags`
(`Piop/Composition/Full/KeccakLink/XkeccakClaims.lean`) proves `Stages.PortBatchTestsGroupFlags`
for the address, steps that keep the data, then the port batch.

## What composes

Stages 7 to 10 compose for the group-flags check: `Stages.groupFlagsChain_checked`
(`Piop/Keccak/Stages/GroupFlagsChain.lean`). The record point (stage 7) and the block (stage 9)
are joined through the steps between them, which keep the oracle data. The bytecode reduction's
test of the member is the `Prop` `Stages.PortBatchTestsGroupFlags`, which
`afterBlock_testsGroupFlags` proves. The steps between are parameters: they are not yet the
host's concrete scripts.

## What does not compose yet

* Stages 3 and 5 are separated by stage 4, which has no certificate. Stage 3's certificate is
  over the GKR tables `keccakTables`, while stage 5's is over the host bundle. Composing them
  needs a lift of the GKR certificate to the host bundle, which does not exist.
* Stage 5's certificate needs its rest to test `RamGathersClose`. That test is stage 6, which
  has no Xkeccak certificate. So stage 5 composes with nothing yet.
* Stage 5's draw has one coefficient per endpoint of `ramEndpoints`. The endpoints depend on the
  output of stages 1 to 4, so the draw's type depends on that output. `ramEndpoints_length`
  fixes the length at `2 + partitions`, but only propositionally.
* The add-on's verifier is not one concrete value. There is no Xkeccak `SlotContents` or
  `ExtensionSlots` value, so `ExtensionProof.sound_of_checked` has no Xkeccak script to certify.

## Errors against the ledger

The full ledger prices a phase at `phaseLoss / |F|`: the largest sum of group losses in one
relation. For the group-flags chain of one partition with `m` record bits:

* Record point. The chain charges $m/|F|$. The ledger's link phase (`FullShape.linkGroups`, one
  phase for every port family) puts the partition's coefficients (loss 1) and its point (loss
  `m`) in one relation, so it charges at least $(m + 1)/|F|$. The ledger charges more. Its extra
  $1/|F|$ is for the link coefficients, which the chain does not use.
* Link block. The chain charges $1/|F|$ for the prefix coefficient. The ledger's record phase of
  the partition (`KeccakShape.recordEvents`) has three relations of loss 1, so it charges
  $1/|F|$. The two are equal.
* With both partitions occupied, Rust draws both record points in the one link phase, each
  family in its own relation (`stages/router/cycles/ports.rs:161`, `PortLinks::push_groups`).
  The ledger charges the largest relation once. The chain certifies one partition's point as a
  draw of its own, so two chains would charge both points. A certificate of the shared link phase
  is missing.
* The ledger charges the bytecode reduction's rounds. The chain charges nothing for them: they
  are inside `Stages.PortBatchTestsGroupFlags`, which `afterBlock_testsGroupFlags` proves at the
  batch's own errors.
-/
