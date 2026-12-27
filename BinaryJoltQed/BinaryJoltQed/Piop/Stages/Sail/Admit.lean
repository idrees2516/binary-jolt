import BinaryJoltQed.Piop.Stages.Sail.InstanceLink

/-!
# Verifier admission of a plain RV64I public instance

The soundness theorem of the plain RV64I PIOP for halting Sail runs
(`rv64iStage_haltingSailRun_sound`, `Piop/Stages/Sail/Cert.lean`) holds at every admitted context
that matches an epoch-1 instance (`AdmittedMatchesInstance`). This file shows that the context
`Verifier.admit` builds matches the instance whenever the statement and the header given to
`Verifier.admit` carry the instance's fields, and that `Verifier.admit` accepts them when the
trace exponent is at most `Verifier.Decode.fixtureTraceMax`.
`rv64iStage_haltingSailRun_sound_of_admit` (`Piop/Stages/Sail/Cert.lean`) consumes
`admit_matchesInstance`.

The two program digests agree at `RV64I`. `Verifier.TrustedProgram` hashes the rows read back
from the packed encoding (`ProgramDigest.nativeRows`), and the instance hashes its source listing
(`ConfiguredProgram.programPreimage`). Every valid row stores the RV64I row of the listed
instruction at its PC, an RV64I instruction keeps its variant as its digest opcode, and no
instruction is listed past the extent, so the two lists of row bytes are equal.

## Main definitions

* `StatementMatchesInstance`: a verifier statement with the program fields and the device of an
  instance's statement.

## Main statements

* `rv64i_programDigest_eq`: the instance's digest is the digest of its program read at RV64I.
* `statementMatchesInstance_eq`: a matching statement is the instance's statement read at RV64I.
* `admit_matchesInstance`: a context that `Verifier.admit` accepts on a matching statement and
  header matches the instance.
* `admit_ofInstance`: `Verifier.admit` accepts the instance's statement and a matching header
  when the trace exponent is at most 28.
-/

namespace BinaryJoltQed.Piop.Stages

open BinaryJoltQed.Bytecode (Configuration)
open BinaryJoltQed.Rv64i (Instr Program Word)
open BinaryJoltQed.Verifier (Admitted)
open BinaryJoltQed.Spec (BaseAdmitted ConfiguredProgram ConfiguredStatement SourceProgram)
open BinaryJoltQed.Spec.Epoch1 (Instance Shape sourceListing)

/-! ## The source listing -/

/-- Looking up `pc` in the listing of `src` over the PCs `pcs` gives `src pc` when `pc` is one
of `pcs` and nothing otherwise. -/
private theorem lookup_listing (src : Program) (pc : Word) : ∀ pcs : List Word,
    (pcs.filterMap fun q => (src q).map fun instr => (q, instr)).lookup pc =
      if pc ∈ pcs then src pc else none
  | [] => rfl
  | q :: qs => by
    have ih := lookup_listing src pc qs
    by_cases e : pc = q
    · subst e
      cases h : src pc <;> simp [h, ih]
    · cases h : src q <;> simp [h, ih, e, List.lookup_cons, beq_eq_false_iff_ne.mpr e]

/-- **The listing recovers the source.** Every instruction of a valid source lies on the PC
grid of the public rows, so reading back the listing on the grid gives the source at every PC.
`crates/binary-jolt-arith/src/bytecode/lower.rs::place` -/
theorem source_sourceListing {cfg : Configuration} {base : BaseAdmitted cfg} {src : Program}
    (listed : SourceProgram cfg base src) :
    Spec.ProgramCheck.source (sourceListing base src) = src := by
  have range : base.pub.PcRangeFits :=
    ⟨base.statement.program.pcRange.aligned, base.statement.program.pcRange.fits⟩
  funext pc
  unfold Spec.ProgramCheck.source sourceListing
  rw [lookup_listing]
  split_ifs with hmem
  · rfl
  · cases h : src pc with
    | none => rfl
    | some instr =>
      obtain ⟨k, _, index, _, _⟩ := listed.lowers pc instr h
      exact absurd (List.mem_map.mpr ⟨k, List.mem_finRange _, Run.pc_of_rowIndex range index⟩)
        hmem

/-! ## The digest rows -/

/-- **The extent of a bytecode row set is at most its number of rows**: the extent is one past
the highest valid row, and every row index lies below the size of the flag array. -/
theorem bytecodeRows_extent_le_size (rows : Verifier.BytecodeRows) :
    rows.extent ≤ rows.flags.size := by
  unfold Verifier.BytecodeRows.extent
  generalize rows.flags.size = n
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    split <;> omega

/-- An instruction outside M has its variant as its digest opcode. -/
private theorem digestOpcode_of_inM {instr : Instr} (hm : instr.inM = false)
    (variant : Bytecode.Variant) :
    ConfiguredProgram.digestOpcode instr variant = Verifier.ProgramDigest.opcode variant := by
  cases instr <;> first | rfl | cases hm

variable {base : BaseAdmitted .rv64i} {src : Program}

/-- At RV64I, a listed instruction at the PC of row `k` makes row `k` valid. -/
private theorem valid_of_source (listed : SourceProgram .rv64i base src)
    (k : Fin (2 ^ base.logKBytecode)) {instr : Instr} (h : src (base.pub.pc k) = some instr) :
    base.pub.valid k = true := by
  have range : base.pub.PcRangeFits :=
    ⟨base.statement.program.pcRange.aligned, base.statement.program.pcRange.fits⟩
  obtain ⟨j, row, index, -, stored⟩ := listed.lowers _ instr h
  rw [Run.rowIndex_pc range k] at index
  cases index
  exact stored.valid

/-- At RV64I, a valid row `k` lists an instruction outside M whose row is stored at row `k`. -/
private theorem source_of_valid (listed : SourceProgram .rv64i base src)
    (k : Fin (2 ^ base.logKBytecode)) (hv : base.pub.valid k = true) :
    ∃ instr, src (base.pub.pc k) = some instr ∧ instr.inM = false ∧
      Rv64i.Configured.lower .rv64i base.lowestAddress.toBitVec (base.pub.pc k) instr =
        some (Rv64i.rowOf base.lowestAddress.toBitVec (base.pub.pc k) instr) ∧
      Protocol.StoresRow base.pub k
        (Rv64i.rowOf base.lowestAddress.toBitVec (base.pub.pc k) instr) := by
  have range : base.pub.PcRangeFits :=
    ⟨base.statement.program.pcRange.aligned, base.statement.program.pcRange.fits⟩
  have hk := Run.rowIndex_pc range k
  obtain ⟨instr, hi⟩ := Option.isSome_iff_exists.mp (listed.listed _ k hk hv)
  obtain ⟨j, row, hj, lower, stored⟩ := listed.lowers _ instr hi
  obtain rfl := Option.some.inj (hj.symm.trans hk)
  obtain ⟨hm, rfl⟩ := configuredLower_rv64i rfl lower
  exact ⟨instr, hi, hm, lower, storesRow_of_configured_rv64i rfl stored⟩

/-- An invalid row has no digest bytes. -/
private theorem digestRow_invalid (listed : SourceProgram .rv64i base src)
    (k : Fin (2 ^ base.logKBytecode)) (hv : base.pub.valid k = false) :
    base.statement.program.digestRow src k.val = none := by
  unfold ConfiguredProgram.digestRow
  cases h : src (base.pub.pc k) with
  | none =>
    change Option.bind (src (base.pub.pc k)) _ = none
    rw [h]
    rfl
  | some instr => exact absurd (valid_of_source listed k h) (by rw [hv]; decide)

/-- **The digest rows of the source are the rows read back from the encoding.** At RV64I the
row bytes the instance hashes for its source listing, over the rows below the extent, are the
row bytes `Verifier.ProgramDigest.nativeRows` reads back from the packed rows.
`crates/binary-jolt-verifier/src/program.rs:148-177` -/
private theorem digestRows_eq (listed : SourceProgram .rv64i base src) :
    (List.range base.statement.program.extent).filterMap
        (base.statement.program.digestRow src) =
      Verifier.ProgramDigest.nativeRows base.lowestAddress
        (base.statement.program.rows.toRows base.statement.program.pcBase base.logKBytecode) := by
  have size : base.statement.program.rows.flags.size = 2 ^ base.logKBytecode :=
    base.statement.program.sized.2.2.2.2.2.2.2.2.2
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le
    (size ▸ bytecodeRows_extent_le_size base.statement.program.rows)
  have tail : ∀ n ∈ (List.range m).map (base.statement.program.rows.extent + ·),
      base.statement.program.digestRow src n = none := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hn
    have lt : base.statement.program.rows.extent + j < 2 ^ base.logKBytecode := by
      rw [hm]
      exact Nat.add_lt_add_left (List.mem_range.mp hj) _
    refine digestRow_invalid listed ⟨_, lt⟩ ?_
    cases hv : base.pub.valid ⟨_, lt⟩
    · rfl
    · have := validRow_lt_extent base.statement.program.rows _ (lt.trans_eq size.symm) hv
      omega
  have whole : (List.range base.statement.program.rows.extent).filterMap
        (base.statement.program.digestRow src) =
      (List.range (2 ^ base.logKBytecode)).filterMap (base.statement.program.digestRow src) := by
    rw [hm, List.range_add, List.filterMap_append, List.filterMap_eq_nil_iff.mpr tail,
      List.append_nil]
  unfold Verifier.ProgramDigest.nativeRows
  refine whole.trans ?_
  rw [← List.map_coe_finRange_eq_range, List.filterMap_map]
  refine List.filterMap_congr fun k _ => ?_
  cases hv : base.pub.valid k
  · have hv0 : (base.statement.program.rows.toRows base.statement.program.pcBase
        base.logKBytecode).valid k = false := hv
    rw [Function.comp_apply, digestRow_invalid listed k hv]
    simp [hv0]
  · obtain ⟨instr, hi, hmI, lower, stored⟩ := source_of_valid listed k hv
    have hrow : Run.storedRow (base.statement.program.rows.toRows base.statement.program.pcBase
        base.logKBytecode) k = Rv64i.rowOf base.lowestAddress.toBitVec (base.pub.pc k) instr := by
      have h := Run.storedRow_of _ _ base.pub _ k instr hmI stored
      exact h
    have hv0 : (base.statement.program.rows.toRows base.statement.program.pcBase
        base.logKBytecode).valid k = true := hv
    have hpc := (Run.rowOf_fields base.lowestAddress.toBitVec (base.pub.pc k) instr).2.2.2.1
    unfold ConfiguredProgram.digestRow
    simp only [Function.comp_apply, hv0, hrow, hpc]
    change ((src (base.pub.pc k)).bind fun j =>
        (Rv64i.Configured.lower .rv64i base.lowestAddress.toBitVec (base.pub.pc k) j).bind
          fun row => row.variant.bind fun v => some (Verifier.ProgramDigest.rowBytes
            base.lowestAddress (base.pub.pc k) row v (ConfiguredProgram.digestOpcode j v))) =
      (Rv64i.rowOf base.lowestAddress.toBitVec (base.pub.pc k) instr).variant.bind fun v =>
        some (Verifier.ProgramDigest.rowBytes base.lowestAddress (base.pub.pc k)
          (Rv64i.rowOf base.lowestAddress.toBitVec (base.pub.pc k) instr) v
          (Verifier.ProgramDigest.opcode v))
    rw [hi, Option.bind_some, lower, Option.bind_some]
    simp only [digestOpcode_of_inM hmI]

/-- **The two digest preimages agree at RV64I.** The outer SHA3-256 input the instance hashes
for its source listing is the one `Verifier.BytecodeRows.publicDigest` hashes for the rows read
back from the packed encoding. -/
theorem epochOnePublic_eq (listed : SourceProgram .rv64i base src) :
    Spec.ProgramCheck.epochOnePublic base.statement.program (sourceListing base src) =
      Verifier.ProgramDigest.publicPreimage .rv64i
        (Verifier.ProgramDigest.programPreimage .rv64i base.lowestAddress
          (Verifier.ProgramDigest.nativeRows base.lowestAddress
            (base.statement.program.rows.toRows base.statement.program.pcBase base.logKBytecode))
          base.statement.program.image)
        base.statement.program.pcBase base.logKBytecode base.statement.program.rows.extent
        base.lowestAddress (Verifier.imageStartOf base.lowestAddress base.statement.program.image)
        (Verifier.logImageWordsOf base.statement.program.image) base.statement.program.entryPc := by
  unfold Spec.ProgramCheck.epochOnePublic ConfiguredProgram.publicPreimage
    ConfiguredProgram.programPreimage
  rw [source_sourceListing listed, digestRows_eq listed]
  rfl

/-- **The digest of a base read at RV64I.** Let the program of an RV64I base carry the SHA3-256
digest of its epoch-1 preimage over the listing of a valid source. Then that digest is the one
`rv64iTrustedProgram` computes from the packed rows, the image and the metadata: the two hash
the same bytes. Rust hashes the rows it decodes, with the family opcode only for family
instructions, which `RV64I` has none of.
`crates/binary-jolt-verifier/src/program.rs:148-177` -/
theorem programDigest_eq_of_rv64i {cfg : Configuration} (hcfg : cfg = .rv64i)
    {base : BaseAdmitted cfg} {src : Program} (listed : SourceProgram cfg base src)
    (digest : base.statement.program.digest.toArray =
      (VCVio.Algorithms.Keccak.sha3Digest256
        (Spec.ProgramCheck.epochOnePublic base.statement.program (sourceListing base src))).data) :
    base.statement.program.digest = (rv64iTrustedProgram hcfg base.statement.program).digest := by
  subst hcfg
  apply Vector.toArray_inj.mp
  rw [digest, epochOnePublic_eq listed]
  rfl

variable {s : Shape} (hcfg : s.configuration = .rv64i)

/-- **The instance digest at RV64I.** The digest of an RV64I instance's statement is the digest
of its program read at RV64I (`rv64iTrustedProgram`), the one Rust's `PublicProgram::new`
computes. -/
theorem rv64i_programDigest_eq (i : Instance s) :
    i.statement.program.digest = (rv64iTrustedProgram hcfg i.base.statement.program).digest := by
  have hst := (admitBase_fields i.checked).1
  have digest := i.digest
  rw [← hst] at digest ⊢
  exact programDigest_eq_of_rv64i hcfg i.sourceProgram digest

/-! ## Matching statements -/

/-- **A verifier statement carries an instance's statement** when its program has the
instance program's bytecode exponent, PC base, entry PC, lowest address, packed rows and image,
and its device has the instance's memory layout, inputs, outputs and panic bit. The digest and
the extent are not listed: `Verifier.TrustedProgram` determines them from these fields. -/
structure StatementMatchesInstance (i : Instance s) (st : Verifier.Statement) : Prop where
  /-- The statement's bytecode exponent is the instance's. -/
  logKBytecode : st.program.logKBytecode = i.statement.program.logKBytecode
  /-- The statement's PC of row 0 is the instance's. -/
  pcBase : st.program.pcBase = i.statement.program.pcBase
  /-- The statement's entry PC is the instance's. -/
  entryPc : st.program.entryPc = i.statement.program.entryPc
  /-- The statement's lowest RAM byte address is the instance's. -/
  lowestAddress : st.program.lowestAddress = i.statement.program.lowestAddress
  /-- The statement's packed rows are the instance's. -/
  rows : st.program.rows = i.statement.program.rows
  /-- The statement's nonzero image words are the instance's. -/
  image : st.program.image = i.statement.program.image
  /-- The statement's memory layout is the instance's. -/
  memoryLayout : st.memoryLayout = i.statement.memoryLayout
  /-- The statement's public inputs are the instance's. -/
  inputs : st.inputs = i.statement.inputs
  /-- The statement's public outputs are the instance's. -/
  outputs : st.outputs = i.statement.outputs
  /-- The statement's panic bit is the instance's. -/
  panic : st.panic = i.statement.panic

/-- **A matching statement is the instance's statement read at RV64I**, and its digest is the
instance's digest. -/
theorem statementMatchesInstance_eq {i : Instance s} {st : Verifier.Statement}
    (hs : StatementMatchesInstance i st) :
    st = rv64iStatement hcfg i.base.statement ∧
      st.program.digest = i.statement.program.digest := by
  have hst := (admitBase_fields i.checked).1
  have eq : st = rv64iStatement hcfg i.base.statement := by
    obtain ⟨hb, hpc, he, hl, hr, hi, hm, hin, hout, hp⟩ := hs
    obtain ⟨⟨b, pc, e, l, r, im, d, hd, _, _, _, _, _, _, _, _, x, hx⟩, ml, inp, out, pv⟩ := st
    dsimp only at hb hpc he hl hr hi hm hin hout hp hd hx
    subst hb hpc he hl hr hi hm hin hout hp hd hx
    rw [hst]
    rfl
  exact ⟨eq, eq ▸ (rv64i_programDigest_eq hcfg i).symm⟩

/-! ## Admission -/

/-- Admission takes its chunk widths from `Verifier.admitLayout` at the header's exponents. -/
private theorem admitChecks_layoutWidths {st : Verifier.Statement} {hdr : Verifier.Decode.Header}
    {adm : Admitted} (accepted : Verifier.admitChecks st hdr = .ok adm) :
    (Verifier.admitLayout hdr.logT.toNat st.program.logKBytecode hdr.logKRam.toNat
      st.program.lowestAddress.toNat).map Subtype.val = .ok adm.widths := by
  unfold Verifier.admitChecks at accepted
  cases layout : Verifier.admitLayout hdr.logT.toNat st.program.logKBytecode hdr.logKRam.toNat
      st.program.lowestAddress.toNat <;>
    simp only [layout, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at accepted
  case error => repeat' first | contradiction | split at accepted
  case ok w =>
    repeat' first | contradiction | split at accepted
    cases accepted
    rfl

/-- Base admission takes its chunk widths from `Verifier.admitLayout`. -/
theorem admitBase_layoutWidths {cfg : Configuration} {statement : ConfiguredStatement cfg}
    {logT logKRam : ℕ} {finalPc : UInt64} {base : BaseAdmitted cfg}
    (accepted : Spec.admitBase statement logT logKRam finalPc = .ok base) :
    (Verifier.admitLayout logT statement.program.logKBytecode logKRam
      statement.program.lowestAddress.toNat).map Subtype.val = .ok base.widths := by
  unfold Spec.admitBase Spec.checkFinish at accepted
  cases layout : Verifier.admitLayout logT statement.program.logKBytecode logKRam
      statement.program.lowestAddress.toNat <;>
    simp only [layout, bind, Except.bind, pure, Except.pure, throw, throwThe,
      MonadExceptOf.throw] at accepted
  case error => repeat' first | contradiction | split at accepted
  case ok w =>
    cases memory : Spec.checkMemoryBounds statement logKRam <;> rw [memory] at accepted <;>
      repeat' first | contradiction | split at accepted
    cases accepted
    rfl

/-- **Verifier admission matches the instance.** Let `Verifier.admit` accept a statement and a
header that carry an RV64I instance's statement (`StatementMatchesInstance`), the shape's trace
and RAM exponents and the instance's final PC. Then the admitted context matches the instance
(`AdmittedMatchesInstance`): its statement is the instance's read at RV64I, its chunk widths and
I/O indices are the base's, and its trace exponent and final PC are the instance's. No bound on
the trace exponent is needed: admission checked it. -/
theorem admit_matchesInstance {i : Instance s} {st : Verifier.Statement}
    {hdr : Verifier.Decode.Header} {adm : Admitted} (hs : StatementMatchesInstance i st)
    (ht : hdr.logT.toNat = s.logT) (hr : hdr.logKRam = s.logKRam) (hf : hdr.finalPc = i.finalPc)
    (accepted : Verifier.admit st hdr = .ok adm) : AdmittedMatchesInstance hcfg i adm := by
  have checks : Verifier.admitChecks st hdr = .ok adm := by
    unfold Verifier.admit at accepted
    cases h : Verifier.admitChecks st hdr <;> rw [h] at accepted <;> cases accepted
    rfl
  obtain ⟨hh, hst, -⟩ := Verifier.admitChecks_fields checks
  have statement := hst.trans (statementMatchesInstance_eq hcfg hs).1
  have layout := admitChecks_layoutWidths checks
  have layout' := admitBase_layoutWidths i.checked
  rw [ht, hr, hs.logKBytecode, hs.lowestAddress] at layout
  have io := adm.ioOf
  rw [statement] at io
  refine ⟨statement, Except.ok.inj (layout.symm.trans layout'),
    Except.ok.inj (io.symm.trans i.base.ioOf), ?_, ?_⟩
  · change adm.header.logT.toNat = _
    rw [hh, ht]
  · change adm.header.finalPc = _
    rw [hh, hf]

/-- The memory check of admission on a statement read at RV64I is the configured one. -/
private theorem checkMemoryBounds_rv64i (st : ConfiguredStatement .rv64i) (logKRam : ℕ) :
    Verifier.checkMemoryBounds (rv64iStatement rfl st) logKRam =
      Spec.checkMemoryBounds st logKRam := rfl

/-- **Admission passes where base admission passes.** At a trace exponent of at most 28,
`Verifier.admitChecks` returns no error on a statement read at RV64I whose base admission
succeeds at the header's exponents and final PC: after its cap on the trace exponent it runs the
same checks in the same order. -/
private theorem admitChecks_ne_error {cfg : Configuration} (hcfg : cfg = .rv64i)
    {st : ConfiguredStatement cfg} {hdr : Verifier.Decode.Header} {base : BaseAdmitted cfg}
    (hlogT : hdr.logT.toNat ≤ Verifier.Decode.fixtureTraceMax)
    (accepted : Spec.admitBase st hdr.logT.toNat hdr.logKRam.toNat hdr.finalPc = .ok base)
    (e : Verifier.AdmissionError) :
    Verifier.admitChecks (rv64iStatement hcfg st) hdr ≠ .error e := by
  subst hcfg
  have h28 : ¬28 < hdr.logT.toNat := Nat.not_lt.mpr hlogT
  unfold Spec.admitBase Spec.checkFinish at accepted
  unfold Verifier.admitChecks
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
    at accepted ⊢
  simp only [checkMemoryBounds_rv64i]
  dsimp only [rv64iStatement, rv64iTrustedProgram, Verifier.TrustedProgram.imageStart,
    Verifier.TrustedProgram.logImageWords, Verifier.Decode.logTMax,
    Verifier.Decode.fixtureTraceMax, ConfiguredProgram.imageStart,
    ConfiguredProgram.logImageWords, ConfiguredProgram.extent] at accepted ⊢
  by_cases h0 : hdr.logT.toNat = 0
  · simp only [h0, ↓reduceIte, reduceCtorEq] at accepted
  by_cases h31 : 31 < hdr.logT.toNat
  · simp only [h0, h31, ↓reduceIte, reduceCtorEq] at accepted
  simp only [h0, h31, h28, ↓reduceIte] at accepted ⊢
  generalize Verifier.admitLayout _ _ _ _ = layout at accepted ⊢
  cases layout with
  | error => cases accepted
  | ok w =>
  dsimp only at accepted ⊢
  generalize Spec.checkMemoryBounds _ _ = memory at accepted ⊢
  cases memory with
  | error => cases accepted
  | ok =>
  dsimp only at accepted ⊢
  generalize Except.mapError _ _ = floor at accepted ⊢
  cases floor with
  | error => cases accepted
  | ok floor =>
  dsimp only at accepted ⊢
  split at accepted
  · cases accepted
  rename_i io hio
  split
  · rename_i hio'
    exact absurd (hio.symm.trans hio') nofun
  rename_i io' hio'
  obtain rfl : io = io' := Except.ok.inj (hio.symm.trans hio')
  by_cases c₁ : 2 ^ hdr.logKRam.toNat < io.maskEnd
  · simp only [c₁, ↓reduceIte, reduceCtorEq] at accepted
  by_cases c₂ : Verifier.imageStartOf st.program.lowestAddress st.program.image < floor
  · simp only [c₁, c₂, ↓reduceIte, reduceCtorEq] at accepted
  by_cases c₃ : 2 ^ hdr.logKRam.toNat < Verifier.imageStartOf st.program.lowestAddress
      st.program.image + 2 ^ Verifier.logImageWordsOf st.program.image
  · simp only [c₁, c₂, c₃, ↓reduceIte, reduceCtorEq] at accepted
  by_cases c₄ : st.program.pcBase.toNat < st.memoryLayout.lowestAddress ∨
      2 ^ hdr.logKRam.toNat < (st.program.pcBase.toNat - st.memoryLayout.lowestAddress +
        4 * st.program.rows.extent + 7) / 8
  · simp only [c₁, c₂, c₃, c₄, ↓reduceIte, reduceCtorEq] at accepted
  simp only [c₁, c₂, c₃, c₄, ↓reduceIte, ↓reduceDIte] at accepted ⊢
  generalize Verifier.checkFinalPc _ _ _ = final at accepted ⊢
  cases final with
  | error => cases accepted
  | ok final =>
  dsimp only at accepted ⊢
  generalize Verifier.adviceRegionsCheck _ _ = advice at accepted ⊢
  cases advice with
  | some advice => cases advice <;> dsimp only at accepted <;> cases accepted
  | none =>
  dsimp only at accepted ⊢
  split at accepted
  · cases accepted
  rename_i pw hpw
  split
  · rename_i hpw'
    exact absurd (hpw.symm.trans hpw') nofun
  exact nofun

/-- **Verifier admission accepts an RV64I instance.** Let the trace exponent of an RV64I instance
be at most `Verifier.Decode.fixtureTraceMax`, 28, the largest one Rust's registered rows admit.
Then for every header with the shape's trace and RAM exponents and the instance's final PC,
whatever its commitment bytes, `Verifier.admit` accepts the instance's statement read at RV64I,
and the admitted context matches the instance. `Spec.admitBase` admits trace exponents up to 31;
every other check of `Verifier.admit` is one that base admission passed.
`crates/binary-jolt-verifier/src/admission/descriptor/rows.rs:35` -/
theorem admit_ofInstance (i : Instance s) (hlogT : s.logT ≤ Verifier.Decode.fixtureTraceMax)
    {hdr : Verifier.Decode.Header} (ht : hdr.logT.toNat = s.logT) (hr : hdr.logKRam = s.logKRam)
    (hf : hdr.finalPc = i.finalPc) :
    ∃ adm, Verifier.admit (rv64iStatement hcfg i.base.statement) hdr = .ok adm ∧
      AdmittedMatchesInstance hcfg i adm := by
  have hst := (admitBase_fields i.checked).1
  have hs : StatementMatchesInstance i (rv64iStatement hcfg i.base.statement) := by
    rw [hst]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have checked := i.checked
  rw [← hst, ← ht, ← hr, ← hf] at checked
  cases h : Verifier.admitChecks (rv64iStatement hcfg i.base.statement) hdr with
  | error e => exact absurd h (admitChecks_ne_error hcfg (ht ▸ hlogT) checked e)
  | ok adm =>
    have accepted : Verifier.admit (rv64iStatement hcfg i.base.statement) hdr = .ok adm := by
      unfold Verifier.admit
      rw [h]
      rfl
    exact ⟨adm, accepted, admit_matchesInstance hcfg hs ht hr hf accepted⟩

end BinaryJoltQed.Piop.Stages
