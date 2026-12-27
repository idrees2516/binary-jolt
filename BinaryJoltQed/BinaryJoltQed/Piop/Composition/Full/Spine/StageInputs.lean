import BinaryJoltQed.Piop.Composition.Full.Spine.Exports

/-!
# The add-on stage inputs that the host records add

The readers of `EndReaders` turn each add-on's endpoint at `reduce.cycles` into its stage's
inputs. Some inputs come from earlier stages. This file defines the records that carry them, and
the list below says where Rust produces and reads each one. All paths are under
`crates/binary-jolt-verifier/src/`.

Each entry gives the input, the line where Rust produces it, the line where Rust reads it, and
the host record that carries it.

Binary products (Xgf128 and the carry-less product):
* the table data: the prover's commitment; read at `verifier/memory/stream.rs::verify`, `:230`
  (`finish`); no host record.
* $r_{\mathrm{bit}}$: `verifier/lanes.rs::RouterSession::read_cycles`, `:732`; read at
  `verifier/memory/stream.rs::verify`, `:155`; `BytecodeDraws.bitPoint`.
* $r_3$: `verifier/lanes.rs::RouterSession::read_cycles`, `:733`; read at
  `verifier/memory/stream.rs::verify`, `:155`; `BytecodeDraws.cyclePoint`.
* $r_5$: `stages/memory/value/verify.rs::Output::r_5`, `:42`; read at
  `verifier/memory/stream.rs::verify`, `:155`; `BytecodeDraws.writePoint`.
* the record draw: `bitz/bridge/coverage/gf.rs::RegisteredProduct::prepare`; read at
  `verifier/memory/stream.rs::verify`, `:230`; `AddonBytecodeDraws.recordDraw`.

Keccak partitions:
* $r_{\mathrm{link}}$ and $\alpha_{\mathrm{lane}}$: `stages/router/cycles/verify.rs:214`; read
  at `statement/keccak.rs:131`; `AddonCycleDraws.keccakFlags`.
* $z_{\mathrm{link}}$, the weights and the count:
  `stages/router/cycles/ports/values.rs::FlagLinkValues`; read at `statement/keccak.rs:131`;
  `AddonCycleDraws.keccakFlags`.
* the address: sent at `stages/link/keccak/framework.rs:250-253`; read at `:65`
  (`early_members`); `BytecodeDraws.keccakLinks`.
* the padding coefficients: `stages/link/keccak/framework.rs:249` (`draw_records`); read at
  `stages/link/keccak_port/link.rs::KeccakPortShape::finish_link`; `BytecodeDraws.keccakLinks`.
* $r_3$ and the aux reads: `verifier/lanes.rs::RouterSession::read_cycles`, `:733`; read at
  `stages/link/keccak_port/link.rs:293`; `BytecodeDraws.cyclePoint`.
* the output count: `stages/link/keccak_port/link.rs:243`; read at
  `stages/link/keccak_port/link.rs::KeccakPortShape::finish_link`; a function of $\log T$.

Xbigint records:
* $r_3$: `verifier/lanes.rs::RouterSession::read_cycles`, `:733`; read at
  `verifier/lanes.rs::RouterSession::read_cycles`, `:743`; `ReduceDraws.cyclePoint`.
* the class draws: `bitz/bridge/bigint.rs:460`; read at `bitz/bridge/bigint_record.rs:298`;
  `AddonCycleDraws.bigintRecords`.
* the registration draws: `bitz/bridge/bigint.rs:302` and `:367`; read at
  `bitz/bridge/bigint.rs:491`; `AddonFrontDraws.bigintRegistration`.
* the membership tensors: `bitz/bridge/bigint.rs:491`; read at `bitz/bridge/bigint_record.rs:298`;
  a function of the records.

How to read the list:
* The product table data is the committed table. The verifier never holds it. It reaches the
  stage only through the opening of the commitment, so no host record can carry it.
* Each product's record draw is the `BinaryRecords` phase of `RegisteredProduct::prepare`.
  `memory.bytecode` runs it after the Keccak record draws (`verifier/memory/stream.rs::verify`,
  `:150`).
* The Keccak flag link draws come from the `Link` phase of `router.cycles`. The prover sends
  the flag link values with the cycle batch. Both are per Keccak partition.
* The Keccak aux reads and output count follow from the cycle layout at $\log T$, $r_3$ and the
  padding coefficients. The flag cells and blocks follow from the partition's placement.
* The Xbigint class draws are the `BigintRecord` phase at the end of `router.cycles`
  (`verifier/lanes.rs::RouterSession::read_cycles`, `:743`). The registration draws come before
  `spartan.outer` (`verifier/commitments/stream.rs::read_body`, `:164-167`).
* Each Xbigint membership tensor is a function of the registration draws, the class draws and
  $r_{\mathrm{bit}}$ (`Bigint.RecordReduction.registeredMembership`).

## Main definitions

* `KeccakFlagLink`: one Keccak partition's flag link draws and values after `router.cycles`.
* `BigintRegistrationDraws`: the Xbigint registration draws before `spartan.outer`.
* `BigintRecordDraws`: the Xbigint `BigintRecord` phase at the end of `router.cycles`.
-/

namespace BinaryJoltQed.Piop.Composition.Full.Spine

open Verifier.Transcript (F128)

/-- **One Keccak partition's flag link after `router.cycles`**: the draws of the partition's
flag family, then the values the prover sends for it.

How to read the fields: the draws come in Rust's order. The port coefficients,
$\alpha_{\mathrm{keep}}$, $\alpha_{\mathrm{lane}}$ and $\alpha_{\mathrm{code}}$ form one coefficient
message. The record
point $r_{\mathrm{link}}$ follows. The values are $z_{\mathrm{link}}$, the flavour weights
$W_f(r_3)$ and the count. A Keccak family has two flavours.

Why one record per partition: Rust draws every flag family in key order. Each Keccak partition
then takes the draw and values of its own family.
`crates/binary-jolt-verifier/src/stages/router/cycles/ports.rs::PortLinks::draw`,
`crates/binary-jolt-verifier/src/claims/router_cycle/ports.rs::FlagLinkDraw`,
`crates/binary-jolt-verifier/src/stages/router/cycles/ports/values.rs::FlagLinkValues`,
`crates/binary-jolt-verifier/src/statement/keccak.rs::CheckedInputs::keccak_port_link` -/
structure KeccakFlagLink : Type where
  /-- The port coefficients, one per family port in descriptor order. -/
  ports : List F128
  /-- The coefficient $\alpha_{\mathrm{keep}}$ on `Inc`. -/
  keep : F128
  /-- The coefficient $\alpha_{\mathrm{lane}}$ on `Advice`. -/
  lane : F128
  /-- The coefficient $\alpha_{\mathrm{code}}$ on `Imm`. -/
  code : F128
  /-- The record point $r_{\mathrm{link}}$, low coordinate first. -/
  linkPoint : List F128
  /-- The link value $z_{\mathrm{link}}$ that the prover sends. -/
  linkValue : F128
  /-- The flavour weights $W_f(r_3)$, in flavour order. -/
  weights : Fin 2 → F128
  /-- The count $\mathrm{count}_P(r_3)$. -/
  count : F128

/-- **One class's two membership coefficients**: $\gamma_A$ on `Advice`, then $\gamma_I$ on `Imm`.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register`,
`crates/binary-jolt-verifier/src/bitz/bridge/classes.rs::MEMBERSHIP_SOURCES` -/
structure BigintMembershipDraw : Type where
  /-- The coefficient $\gamma_A$ of the `Advice` weight. -/
  advice : F128
  /-- The coefficient $\gamma_I$ of the `Imm` weight. -/
  imm : F128

/-- **The Xbigint registration draws before `spartan.outer`**, in Rust's order.

How to read the fields: the `BigintRegistration` phase draws one point $\tau$ per class. Then
the transcript draws one coefficient per native RAM endpoint. Then each class draws its two
membership coefficients.
`crates/binary-jolt-verifier/src/verifier/commitments/stream.rs::read_body`,
`:164-167` (`register`),
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::register` -/
structure BigintRegistrationDraws : Type where
  /-- The point $\tau$ of each class, in class order. -/
  points : List (List F128)
  /-- The coefficient of each native RAM endpoint, in endpoint order. -/
  endpoints : List F128
  /-- The membership coefficients of each class, in class order. -/
  membership : List BigintMembershipDraw

/-- **One class's own draws in the `BigintRecord` phase**: $\beta$, the point $\tau$, then the
mirror and padding coefficients.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::prepare`,
`crates/binary-jolt-verifier/src/bitz/bridge/bigint_record.rs::BigintRecordReduction::prepare` -/
structure BigintClassDraw : Type where
  /-- The coverage coefficient $\beta$. -/
  coverage : F128
  /-- The certificate point $\tau$. -/
  tau : List F128
  /-- The mirror and padding coefficients. -/
  mirror : List F128

/-- **The Xbigint `BigintRecord` phase at the end of `router.cycles`**: the coefficients of the
pushed weights, then each class's own draws.

How to read `pushed`: class $j$ of $n$ has its `Advice` coefficient at position $j$ and its
`Imm` coefficient at position $j + n$.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::RegisteredBigint::prepare` -/
structure BigintRecordDraws : Type where
  /-- The coefficients of the pushed weights. -/
  pushed : List F128
  /-- Each class's own draws, in class order. -/
  classes : List BigintClassDraw

/-- **The pushed coefficients have two entries per class**, as Rust's `pushed_count` requires.
`crates/binary-jolt-verifier/src/bitz/bridge/bigint.rs::pushed_count` -/
def BigintRecordDraws.WellFormed (d : BigintRecordDraws) : Prop :=
  d.pushed.length = 2 * d.classes.length

end BinaryJoltQed.Piop.Composition.Full.Spine
