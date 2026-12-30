import BinaryJoltQed.Piop.Integer.Proofs.DecoderPairs
import BinaryJoltQed.Piop.Stages.M.Outer.Blocks
import BinaryJoltQed.Piop.Stages.M.Outer.DecoderCert

/-!
# The decoder handoff from the integer front to `spartan.outer`

The integer front ends with a split of its leaf claim into pieces, one per primitive source of the
M records (`IntegerStage.claims`). The quotient and gap pieces of the `REM` and `REMW` classes are
the *decoder pieces*: Rust partitions them out of the bound leaves
(`crates/binary-jolt-verifier/src/bitz/leaves.rs:267-270`, `BoundLeaves::split_decoder`) and hands
them to the sparse prologue of `spartan.outer`, which looks up for each piece the class block of
its opcode (`crates/binary-jolt-verifier/src/bitz/sparse.rs:713-736`).

This file reads the two pieces of a class block from the front's split, `decoderInput`, and
proves that the front's decoder claims on the logical record bits all hold exactly when every
decoder class block's pieces hold on its records (`decoderHandoff_rv64im`).

It needs no premise. The routing of the decoder claims, `DecoderRouting`, says that for every
split the front's decoder claims are paired in order with its decoder entries, and each claim's
linear functional on the logical bits equals the entry's projection of the records of its class
block, on every record assignment. It is the decoder part of `Integer.SparseRouting` and holds
for every context (`decoderRouting`, from `Integer.Decoders.decoder_pairs`). The proof here adds
three facts: the decoder entries come from distinct catalogue sources (the catalogue order is
duplicate-free), the class blocks have distinct opcodes, and a block whose class has no entry
gets the zero piece, which is true on any records.

The family is indexed by the class blocks of the layout, one per reserved opcode, which is what
Rust visits (`IntegerLayout::m_blocks`,
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs:611-615`) and what
`Rv64imContext.outerSteps` iterates, so `decoderStep_before` covers every decoder draw.

## Main definitions

* `Rv64imContext.DecoderRouting`: the decoder claims are the entries' projections.
* `Rv64imContext.decoderEntry`: the front's decoder entry of an opcode and a part.
* `Rv64imContext.decoderInput`: the two pieces of a block, read from the split.
* `Rv64imContext.DecoderClass`, `Rv64imContext.decoderClassBlock`: the decoder class blocks.

## Main statements

* `Rv64imContext.decoderRouting`: the decoder routing holds.
* `Rv64imContext.decoderHandoff_rv64im`: `DecoderHandoff` at the decoder class blocks.
* `Rv64imContext.decoderInput_holds`: the front's output gives every class block's pieces.
* `Rv64imContext.decoderStep_before`: the claim before every decoder draw of `outerStage` holds.
* `Rv64imContext.outerStage_decoder_cert`: the stage at `decoderInput` is certified, and the
  claim before each decoder draw holds.
-/

noncomputable section

namespace BinaryJoltQed.Piop.Stages

open Interactive
open BinaryJoltQed.Piop.Integer
open BinaryJoltQed.Piop.Integer.Records (MOpcode MRecord Block MLayout DecoderPart DecoderPiece
  SparseShape decoderProjection recordAt dummyRecord)
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Verifier.Transcript (F128)

/-- The primitive source of a decoder part: the quotient or the gap of the advice word. -/
def decoderPartSource : DecoderPart → RecordSource
  | .quotient => .quotient
  | .gap => .gap

/-- The index of a part among a block's two pieces: `0` the quotient, `1` the gap. -/
def decoderPartIndex : DecoderPart → Fin 2
  | .quotient => 0
  | .gap => 1

/-- The piece at the index of a part is that part: the quotient is piece `0`, the gap piece `1`.
-/
theorem decoderPart_index (part : DecoderPart) : decoderPart (decoderPartIndex part) = part := by
  cases part <;> rfl

/-- **The class blocks have distinct opcodes**: each reserved opcode has one class block. -/
theorem classBlock_eq {layout : MLayout} {b b' : Block} (hb : b ∈ layout.classBlocks)
    (hb' : b' ∈ layout.classBlocks) (op : b.opcode = b'.opcode) : b = b' := by
  obtain ⟨_, -, rfl⟩ := List.mem_map.mp hb
  obtain ⟨_, -, rfl⟩ := List.mem_map.mp hb'
  cases op
  rfl

/-- A class block holds the live count of its opcode. -/
theorem classBlock_records {layout : MLayout} {b : Block} (hb : b ∈ layout.classBlocks) :
    b.records = layout.counts b.opcode := by
  obtain ⟨_, -, rfl⟩ := List.mem_map.mp hb
  rfl

/-- **The split order lists each source once**: the catalogue has distinct entries, since its
order is the deduplicated list of first reads
(`crates/binary-jolt-verifier/src/bitz/leaves/compile/sizes.rs::original_sizes`). -/
theorem catalogue_injective {plan : ConfiguredLayout} {sources : LogicalSources plan.system.logBits}
    (catalogue : SourceCatalogue plan sources) : Function.Injective catalogue.entry := by
  refine List.nodup_ofFn.mp ?_
  rw [catalogue.order]
  exact List.nodup_reverse.mpr (List.nodup_dedup _)

namespace Rv64imContext

variable (ctx : Rv64imContext)

/-- **The front's decoder claims are the projections of its decoder entries.** For every split,
the decoder claims of the front and its decoder entries (`IntegerStage.decoderEntries`) pair up in
order, and for each pair: the claim's value is the entry's value, the entry's opcode is `REM` or
`REMW`, it has a class block, and on every record assignment the claim's functional on the
logical bits equals the entry's projection of the records of that block, with the public dummy
past the live count. It holds for every context (`decoderRouting`).
`crates/binary-jolt-verifier/src/bitz/leaves.rs::CompiledLeaves::bind`,
`crates/binary-jolt-verifier/src/bitz/sparse.rs:713-736` -/
def DecoderRouting : Prop :=
  ∀ split : ctx.front.Split, List.Forall₂
    (fun (c : LogicalClaim ctx.front.plan.system.logBits) (e : DecoderPiece × F128) =>
      c.value = e.2 ∧ e.1.opcode.shape = .rem ∧
      ∃ blk ∈ ctx.front.plan.layout.classBlocks, blk.opcode = e.1.opcode ∧
        ∀ records, ∑ bit, c.weight bit * bitValue (ctx.front.plan.bitsOf records bit) =
          decoderProjection blk.opcode blk.logCapacity
            (recordAt ctx.front.plan.layout.counts records blk.opcode) e.1)
    (ctx.front.claims split).decoder (ctx.front.decoderEntries split)

/-- **The decoder routing holds for every RV64IM context**: it is the pairing of the front's
decoder claims with its decoder entries (`Integer.Decoders.decoder_pairs`), and a decoder entry's
opcode has the signed-remainder shape.
`crates/binary-jolt-verifier/src/bitz/sparse/decoder.rs::DecoderWeights::contract_at` -/
theorem decoderRouting : ctx.DecoderRouting := fun split =>
  (Decoders.decoder_pairs ctx.front split).imp fun _ _ pair =>
    ⟨pair.2.2.1, by simpa [SparseShape.hasDecoder] using pair.1, pair.2.2.2.2⟩

/-- **The decoder entry of an opcode and a part**: the first decoder entry of the front's split
whose catalogue source is that part of that opcode, with its weight on the local records and its
claimed value. It is unique when it exists (`decoderEntry_unique`). -/
def decoderEntry (split : ctx.front.Split) (op : MOpcode) (part : DecoderPart) :
    Option (DecoderPiece × F128) :=
  (ctx.front.decoderEntries split).find? fun e => decide (e.1.opcode = op ∧ e.1.part = part)

/-- **The two decoder pieces of a block, read from the front's split**: for piece `j` (`0` the
quotient, `1` the gap), the weight and the claimed value of the decoder entry of the block's
opcode, or the zero piece when the split has none. Rust looks up the class block of each decoder
piece by its opcode and fails on a piece with no block
(`crates/binary-jolt-verifier/src/bitz/sparse.rs:713-725`); here the lookup goes the other way,
and a zero piece is true on any records. -/
def decoderInput (block : Block) (split : ctx.front.Split) : DecoderInput where
  weight j := ((ctx.decoderEntry split block.opcode (decoderPart j)).map fun e => e.1.weight).getD 0
  value j := ((ctx.decoderEntry split block.opcode (decoderPart j)).map Prod.snd).getD 0

/-- **The decoder class blocks**: the class blocks of the layout, one per reserved opcode, whose
class is the signed remainder (`REM`, `REMW`).
`crates/binary-jolt-verifier/src/bitz/piop/layout.rs:611-615` -/
abbrev DecoderClass : Type :=
  {b : Block // b ∈ ctx.front.plan.layout.classBlocks ∧ b.opcode.shape = .rem}

/-- The decoder block of a decoder class block, on the records of `blockRecords`, as in
`Rv64imContext.blockSteps`. -/
def decoderClassBlock (b : ctx.DecoderClass) : DecoderBlock ctx.front.extended :=
  ⟨b.1.opcode, b.2.2, b.1.logCapacity, b.1.records, ctx.blockRecords b.1⟩

variable {ctx} {split : ctx.front.Split}

/-- A decoder entry comes from one catalogue source, the part of its opcode, and carries that
source's weight and split value. -/
theorem decoderEntries_source {x : DecoderPiece × F128}
    (hx : x ∈ ctx.front.decoderEntries split) :
    ∃ p, ctx.front.catalogue.entry p = (x.1.opcode, decoderPartSource x.1.part) ∧
      x = (⟨(ctx.front.catalogue.entry p).1, x.1.part,
        decoderWeightAt ctx.front.plan (ctx.front.originalWeight split)
          (ctx.front.catalogue.entry p)⟩,
        split.values.1 p) := by
  obtain ⟨p, -, hp⟩ := List.mem_filterMap.mp hx
  refine ⟨p, ?_⟩
  dsimp only at hp
  generalize ctx.front.catalogue.entry p = en at hp ⊢
  obtain ⟨op, src⟩ := en
  cases src with
  | word _ => cases hp
  | flag _ => cases hp
  | quotient => cases hp; exact ⟨rfl, rfl⟩
  | gap => cases hp; exact ⟨rfl, rfl⟩

/-- **The decoder entries have distinct keys**: two entries of the same opcode and part are equal,
since they come from the same catalogue source. -/
theorem decoderEntry_unique {x e : DecoderPiece × F128}
    (hx : x ∈ ctx.front.decoderEntries split) (he : e ∈ ctx.front.decoderEntries split)
    (op : x.1.opcode = e.1.opcode) (part : x.1.part = e.1.part) : x = e := by
  obtain ⟨p, kp, ep⟩ := decoderEntries_source hx
  obtain ⟨q, kq, eq⟩ := decoderEntries_source he
  obtain rfl : p = q := catalogue_injective _ (by rw [kp, kq, op, part])
  rw [ep, eq, part]

/-- A found entry is a decoder entry of the opcode and part that the lookup asked for. -/
theorem decoderEntry_key {op : MOpcode} {part : DecoderPart} {e : DecoderPiece × F128}
    (h : ctx.decoderEntry split op part = some e) :
    e ∈ ctx.front.decoderEntries split ∧ e.1.opcode = op ∧ e.1.part = part := by
  unfold decoderEntry at h
  have key : decide (e.1.opcode = op ∧ e.1.part = part) = true :=
    List.find?_some
      (p := fun x : DecoderPiece × F128 => decide (x.1.opcode = op ∧ x.1.part = part)) h
  exact ⟨List.mem_of_find?_eq_some h, of_decide_eq_true key⟩

/-- The lookup finds every decoder entry by its opcode and part. -/
theorem decoderEntry_of_mem {e : DecoderPiece × F128} (he : e ∈ ctx.front.decoderEntries split) :
    ctx.decoderEntry split e.1.opcode e.1.part = some e := by
  cases hf : ctx.decoderEntry split e.1.opcode e.1.part with
  | none =>
    unfold decoderEntry at hf
    exact absurd (List.find?_eq_none.mp hf e he) (by simp)
  | some x =>
    obtain ⟨hx, op, part⟩ := decoderEntry_key hf
    rw [decoderEntry_unique hx he op part]

/-- **The piece of a found entry**: piece `j` of `decoderInput` is the entry's piece, and its
value is the entry's value. -/
theorem decoderInput_piece {b : ctx.DecoderClass} {j : Fin 2} {e : DecoderPiece × F128}
    (h : ctx.decoderEntry split b.1.opcode (decoderPart j) = some e) :
    (ctx.decoderClassBlock b).piece (ctx.decoderInput b.1 split) j = e.1 ∧
      (ctx.decoderInput b.1 split).value j = e.2 := by
  obtain ⟨-, key⟩ := decoderEntry_key h
  obtain ⟨⟨op, part, w⟩, v⟩ := e
  obtain ⟨rfl, rfl⟩ := key
  simp [DecoderBlock.piece, decoderInput, decoderClassBlock, h]

/-- On a class block the records of `blockRecords` are the live records with the dummy padding,
as the routing of the front reads them. -/
theorem blockRecords_class {b : Block} (hb : b ∈ ctx.front.plan.layout.classBlocks)
    (d : ctx.front.extended.Data) :
    ctx.blockRecords b d =
      recordAt ctx.front.plan.layout.counts (ctx.front.plan.recordsOf (ctx.front.witness d.1))
        b.opcode := by
  funext i
  unfold blockRecords recordAt
  rw [classBlock_records hb]

/-- **One routed decoder claim**, from `DecoderRouting`. For index `i` of the decoder entries,
the decoder claim at `i` exists, the entry's opcode has a decoder, and the claim holds on the
front's bits exactly when the entry's value is its projection of the records of the class block
of its opcode. -/
theorem decoder_routed (routing : ctx.DecoderRouting) (d : ctx.front.extended.Data) {i : ℕ}
    (hi : i < (ctx.front.decoderEntries split).length) :
    ∃ hc : i < (ctx.front.claims split).decoder.length,
      ((ctx.front.decoderEntries split)[i]).1.opcode.shape = .rem ∧
      ∃ blk ∈ ctx.front.plan.layout.classBlocks,
        blk.opcode = ((ctx.front.decoderEntries split)[i]).1.opcode ∧
        (((ctx.front.claims split).decoder[i]).Holds (ctx.front.bits d.1) ↔
          ((ctx.front.decoderEntries split)[i]).2 = decoderProjection blk.opcode blk.logCapacity
            (recordAt ctx.front.plan.layout.counts
              (ctx.front.plan.recordsOf (ctx.front.witness d.1)) blk.opcode)
            ((ctx.front.decoderEntries split)[i]).1) := by
  obtain ⟨len, pairs⟩ := List.forall₂_iff_get.mp (routing split)
  have hc : i < (ctx.front.claims split).decoder.length := len ▸ hi
  obtain ⟨hval, rem, blk, hblk, hop, hsum⟩ := pairs i hc hi
  simp only [List.get_eq_getElem] at hval rem hop hsum
  refine ⟨hc, rem, blk, hblk, hop, ?_⟩
  change _ = ∑ index, _ * bitValue (ctx.front.plan.bitsOf
    (ctx.front.plan.recordsOf (ctx.front.witness d.1)) index) ↔ _
  rw [hsum, hval]

end Rv64imContext

namespace Rv64imContext

variable (ctx : Rv64imContext)

/-- **The front's decoder claims are the decoder class blocks' pieces.** For every split of the
integer front of RV64IM and every data after the front: the front's quotient and gap claims on
the logical record bits all hold exactly when, for every class block of `REM` or `REMW`, the two
pieces that `decoderInput` reads from the split hold on the block's records. The proof uses the
decoder routing of the front (`decoderRouting`), that the entries have distinct sources, and that
the class blocks have distinct opcodes.
`crates/binary-jolt-verifier/src/bitz/leaves.rs:267-270`,
`crates/binary-jolt-verifier/src/bitz/sparse.rs:713-736` -/
theorem decoderHandoff_rv64im :
    DecoderHandoff ctx ctx.decoderClassBlock fun b => ctx.decoderInput b.1 := by
  have routing := ctx.decoderRouting
  intro split d
  constructor
  · intro H b j
    change (ctx.decoderInput b.1 split).value j = decoderProjection b.1.opcode b.1.logCapacity
      (ctx.blockRecords b.1 d) ((ctx.decoderClassBlock b).piece (ctx.decoderInput b.1 split) j)
    cases hf : ctx.decoderEntry split b.1.opcode (decoderPart j) with
    | none =>
      simp [decoderInput, DecoderBlock.piece, decoderClassBlock, hf, decoderProjection]
    | some e =>
      obtain ⟨piece, value⟩ := decoderInput_piece hf
      obtain ⟨mem, key⟩ := decoderEntry_key hf
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp mem
      obtain ⟨hc, -, blk, hblk, hop, hiff⟩ := decoder_routed (split := split) routing d hi
      obtain rfl : blk = b.1 := classBlock_eq hblk b.2.1 (hop.trans key.1)
      rw [piece, value, blockRecords_class b.2.1]
      exact hiff.mp (H _ (List.getElem_mem hc))
  · intro H c hc
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    have hn : i < (ctx.front.decoderEntries split).length :=
      (List.forall₂_iff_get.mp (routing split)).1 ▸ hi
    obtain ⟨hc', rem, blk, hblk, hop, hiff⟩ := decoder_routed (split := split) routing d hn
    refine hiff.mpr ?_
    let e := (ctx.front.decoderEntries split)[i]
    let b : ctx.DecoderClass := ⟨blk, hblk, hop ▸ rem⟩
    have found : ctx.decoderEntry split b.1.opcode
        (decoderPart (decoderPartIndex e.1.part)) = some e := by
      rw [decoderPart_index, show b.1.opcode = e.1.opcode from hop]
      exact decoderEntry_of_mem (List.getElem_mem hn)
    obtain ⟨piece, value⟩ := decoderInput_piece found
    have holds := H b (decoderPartIndex e.1.part)
    rw [piece, value] at holds
    change e.2 = decoderProjection blk.opcode blk.logCapacity (ctx.blockRecords blk d) e.1 at holds
    rwa [blockRecords_class hblk] at holds

/-- **The front's true output gives every decoder class block's true pieces**: on a front output
in the front's output language, the pieces that `decoderInput` reads from the split hold on the
records of every class block of `REM` or `REMW`. This is `decoderHandoff_holds` at
`decoderHandoff_rv64im`. -/
theorem decoderInput_holds
    {y : (ctx.front.Stage × ctx.front.Split) × ctx.front.extended.Data}
    (hy : y ∈ ctx.front.outputLanguage) (b : ctx.DecoderClass) :
    (ctx.decoderInput b.1 y.1.2).Holds (ctx.decoderClassBlock b) y.2 :=
  decoderHandoff_holds ctx.decoderHandoff_rv64im hy b

/-- **The claim before every decoder draw of `outerStage` holds** on a true front output. The
decoder draws of `outerStage` are the steps `blockDecoderSteps decoderInput block` of the class
blocks `block` that `outerSteps` visits; before each, the pieces that `decoderInput` reads from
the split hold on the block's records.
`crates/binary-jolt-verifier/src/bitz/sparse.rs:772-789` -/
theorem decoderStep_before
    {y : (ctx.front.Stage × ctx.front.Split) × ctx.front.extended.Data}
    (hy : y ∈ ctx.front.outputLanguage) {block : Block}
    (hb : block ∈ ctx.front.plan.layout.classBlocks)
    {s : DrawStep ctx.front.extended ctx.FrontOutput}
    (hs : s ∈ ctx.blockDecoderSteps ctx.decoderInput block) : s.Before y.1 y.2 := by
  unfold blockDecoderSteps at hs
  split at hs
  · rename_i h
    rw [List.mem_singleton] at hs
    subst hs
    exact ctx.decoderInput_holds hy ⟨block, hb, h⟩
  · exact absurd hs List.not_mem_nil

variable {admitted : Admitted} (bitsOf : ctx.front.extended.Data → BitTable admitted)
  (bytecode : Memory.Bytecode.NativeConfiguration admitted) (routes : Protocol.Routes.Context)
  (Rest : ctx.FrontOutput → ctx.front.extended.Data → Prop)

/-- **The hosted `spartan.outer` of RV64IM at the decoder pieces read from the split** is
certified, and on every true front output the claim before each of its decoder draws holds: the
draws of the class blocks that `outerSteps` visits read pieces that hold on the blocks' records.
`crates/binary-jolt-verifier/src/bitz/sparse.rs:738-817` (the decoder draws at 771-803) -/
theorem outerStage_decoder_cert :
    (ctx.outerStage ctx.decoderInput bitsOf bytecode routes Rest).Cert ∧
    ∀ y ∈ ctx.front.outputLanguage, ∀ block ∈ ctx.front.plan.layout.classBlocks,
      ∀ s ∈ ctx.blockDecoderSteps ctx.decoderInput block, s.Before y.1 y.2 :=
  ⟨ctx.outerStage_cert _ bitsOf bytecode routes Rest,
    fun _ hy _ hb _ hs => ctx.decoderStep_before hy hb hs⟩

end Rv64imContext

end BinaryJoltQed.Piop.Stages
