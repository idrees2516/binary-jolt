import BinaryJoltQed.Piop.Composition.Full.Proofs.Schedule.Span.MetadataProgram

/-!
# The RV64I view of a committed program key

A committed key gives the verifier no rows: only its metadata words, among them the PC base, the
extent, the image start and the image exponent. The cycle reduction reads the trace exponent and
the widths of its admitted context, and admission reads the metadata, the image region and the
extent. So a stand-in program with the key's metadata gives the same context: a FENCE at each
row below the extent (`fenceRows` over a table that sets only the valid bits), and a two-word
image whose first index is the key's image start and whose span is $2^m$ words.
`crates/binary-jolt-verifier/src/key.rs::ProgramMetadata`,
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::from_upstream`

The stand-in needs a key with at least one row. Rust's key check permits an extent of 0
(`crates/binary-jolt-arith/src/bytecode/table.rs:94-96`), but a `TrustedProgram` has a valid
row 0. Under `ap` the instance excludes such a key (`Instance.extent_pos_of_ap`); without `ap`
it does not, and `EmptyKey.lean` shows that then every witness satisfies the full relation.

## Main definitions

* `validRows`: a table whose rows below the extent hold only the valid bit.
* `keyImage`: two image words that span the key's image region.
* `Instance.keyProgram`: the RV64I view of a committed key as a trusted program.
* `Instance.committedContext`: the placed context of a full statement with a committed key.
* `Instance.placedContextOf`: the placed context in either program mode.

## Main results

* `Instance.keyProgram_atFrame`: the view is at the frame.
* `Instance.placedContextOf_widths`, `Instance.placedContextOf_logT`: the placed context has the
  shape's placement widths and trace exponent.
* `Instance.extent_pos_of_ap`: under `ap` a committed key has at least one row.
-/

namespace BinaryJoltQed.Spec.Full.Epoch1

open Protocol Verifier
open BinaryJoltQed.Full (InstructionSet)

section Rows

/-- A table of $2^b$ rows whose rows below `extent` carry only the valid bit. -/
def validRows (b extent : ℕ) : BytecodeRows :=
  let zero := Array.replicate (2 ^ b) (0 : UInt64)
  { imm := zero, pcImm := zero, variant := zero, shiftKind := zero, accessKind := zero
    keyKind := zero, rs1Ra := zero, rs2Ra := zero, rdWa := zero
    flags := Array.ofFn fun k : Fin (2 ^ b) => if k.val < extent then 4 else 0 }

theorem validRows_sized (b extent : ℕ) : (validRows b extent).Sized b := by
  simp [BytecodeRows.Sized, validRows]

/-- Row `k` of the table is valid exactly when it lies below the extent. -/
private theorem validRows_flag {b extent : ℕ} (fits : extent ≤ 2 ^ b) (k : ℕ) :
    ((validRows b extent).flags.getD k 0).toBitVec.getLsbD 2 = decide (k < extent) := by
  by_cases bound : k < 2 ^ b
  · by_cases below : k < extent <;> simp [validRows, Array.getD, bound, below]
  · simp [validRows, Array.getD, bound, show ¬k < extent by omega]

/-- One past the last index below `extent` among the first `n` is `min n extent`. -/
private theorem foldl_below (extent : ℕ) :
    ∀ n, (List.range n).foldl (fun acc k => if decide (k < extent) = true then k + 1 else acc)
      0 = min n extent
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.foldl_append, foldl_below extent n]
    simp only [List.foldl_cons, List.foldl_nil, decide_eq_true_eq]
    split <;> omega

theorem validRows_extent {b extent : ℕ} (fits : extent ≤ 2 ^ b) :
    (validRows b extent).extent = extent := by
  have size : (validRows b extent).flags.size = 2 ^ b := by simp [validRows]
  unfold BytecodeRows.extent
  simp only [validRows_flag fits, size]
  rw [foldl_below]
  omega

theorem validRows_first {b extent : ℕ} {pcBase : UInt64} (nonempty : 0 < extent) :
    ((validRows b extent).toRows pcBase b).valid ⟨0, Nat.two_pow_pos _⟩ = true := by
  change ((validRows b extent).flags.getD 0 0).toBitVec.getLsbD 2 = true
  simp [validRows, Array.getD, nonempty]

end Rows

section Image

/-- Two nonzero image words at the first and last word of the region of $2^m$ words from
`start`: the image region of a key with image start `start` and image exponent `m`. -/
def keyImage (start : UInt64) (m : ℕ) : Array (UInt64 × UInt64) :=
  #[(start, 1), (UInt64.ofNat (start.toNat + 2 ^ m - 1), 1)]

variable {start : UInt64} {m : ℕ}

private theorem keyImage_last (fits : start.toNat + 2 ^ m ≤ 2 ^ 64) :
    (UInt64.ofNat (start.toNat + 2 ^ m - 1)).toNat = start.toNat + 2 ^ m - 1 := by
  rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by have := Nat.two_pow_pos m; omega)]

theorem keyImage_start (lowest : UInt64) : imageStartOf lowest (keyImage start m) = start.toNat :=
  rfl

/-- The bit width of $2^m - 1$ is $m$. -/
private theorem bitWidth_pow_sub_one (wide : 1 ≤ m) : bitWidth (2 ^ m - 1) = m := by
  have half : 2 ^ m = 2 * 2 ^ (m - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have pos := Nat.two_pow_pos (m - 1)
  have nonzero : 2 ^ m - 1 ≠ 0 := by omega
  have upper := (Nat.log2_lt nonzero).2 (show 2 ^ m - 1 < 2 ^ m by omega)
  have lower : m - 1 ≤ Nat.log2 (2 ^ m - 1) := by
    by_contra small
    have above := (Nat.log2_lt nonzero).1 (Nat.lt_succ_self (Nat.log2 (2 ^ m - 1)))
    have mono := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show Nat.log2 (2 ^ m - 1) + 1 ≤ m - 1 by omega)
    omega
  simp only [bitWidth, nonzero, ↓reduceIte]
  omega

theorem keyImage_logWords (range : 2 ≤ m) (fits : start.toNat + 2 ^ m ≤ 2 ^ 64) :
    logImageWordsOf (keyImage start m) = m := by
  have last := keyImage_last fits
  have pos := Nat.two_pow_pos m
  simp only [logImageWordsOf, keyImage]
  change max (bitWidth ((UInt64.ofNat (start.toNat + 2 ^ m - 1)).toNat - start.toNat + 1 - 1))
    2 = m
  rw [last, show start.toNat + 2 ^ m - 1 - start.toNat + 1 - 1 = 2 ^ m - 1 by omega,
    bitWidth_pow_sub_one (by omega)]
  omega

/-- The two words pass the image checks of `describe` when the region lies inside a RAM of
`2^a` words from `lowest` that ends by $2^{64}$, and $2 \le m \le 26$.
`crates/binary-jolt-verifier/src/program.rs::image_bounds` -/
theorem keyImage_ok {lowest : UInt64} {a : ℕ} (range : 2 ≤ m ∧ m ≤ 26)
    (inRam : start.toNat + 2 ^ m ≤ 2 ^ a) (ram : lowest.toNat + 8 * 2 ^ a ≤ 2 ^ 64) :
    ImageOk lowest (keyImage start m) := by
  have pos := Nat.two_pow_pos m
  have fits : start.toNat + 2 ^ m ≤ 2 ^ 64 := by omega
  have last := keyImage_last fits
  have four : 4 ≤ 2 ^ m := by
    calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) range.1
  refine ⟨?_, by simp [keyImage], ?_, by simp [keyImage], ?_⟩
  · simp only [keyImage, List.pairwise_cons, List.mem_singleton, forall_eq,
      List.not_mem_nil, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
    rw [UInt64.lt_iff_toNat_lt, last]
    omega
  · simp [keyImage]
    omega
  · rw [keyImage_logWords range.1 fits]
    exact range.2

end Image

namespace Instance

variable {I : InstructionSet} {oracle : CommittedOracle I} {s : Shape} (x : Instance I oracle s)
  {key : ValidMetadata s.configuration} (index : s.index = .committed key)

include x index in
/-- The shape's committed key passed `KeyFits`. -/
theorem keyFits : KeyFits key s.logKRam.toNat s.logKBytecode s.records := by
  have fits := x.admitted.fits
  rw [show s.program = .committed key from index] at fits
  exact fits

include index in
/-- The key's PC range is the frame's: aligned and below $2^{64}$.
`crates/binary-jolt-arith/src/bytecode/table.rs::Bytecode::check_aperture` -/
theorem key_pcRange :
    ((validRows x.frame.logKBytecode x.frame.extent).toRows x.frame.metadata.pcBase
      x.frame.logKBytecode).PcRangeFits := by
  obtain ⟨names, -⟩ := x.keyMatches key index
  have aligned := key.pcAligned
  have noWrap := key.noWrap
  rw [names] at aligned noWrap
  exact ⟨aligned, noWrap⟩

include index in
theorem key_extentFits : x.frame.extent ≤ 2 ^ x.frame.logKBytecode := by
  obtain ⟨names, extent⟩ := x.keyMatches key index
  have fits := key.extentFits
  rw [names, extent] at fits
  exact fits

include index in
/-- The key's image region lies inside the frame's RAM. Rust's `ImageOutsideRam` check passed.
`crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::check_finish` -/
theorem key_imageInRam :
    key.imageStart.toNat + 2 ^ key.logImageWords ≤ 2 ^ x.frame.logKRam := by
  rw [x.ramExponent]
  exact (x.keyFits index).imageEnd

include index in
/-- The FENCE rows of the key's valid table end at the frame's extent. -/
theorem key_rowsExtent :
    (fenceRows x.frame.metadata (validRows x.frame.logKBytecode x.frame.extent)).extent =
      x.frame.extent := by
  rw [fenceRows_extent _ _ (validRows_sized _ _), validRows_extent (x.key_extentFits index)]

include index in
/-- The FENCE rows of a key with a row are encoded RV64I source rows with a valid row 0. -/
theorem key_encoded (nonempty : key.extent.toNat ≠ 0) :
    let rows := (fenceRows x.frame.metadata (validRows x.frame.logKBytecode x.frame.extent)).toRows
      x.frame.metadata.pcBase x.frame.logKBytecode
    RowsEncoded x.frame.lowestAddress.toBitVec rows ∧
    Run.SourceRows x.frame.lowestAddress.toBitVec rows ∧
    rows.valid ⟨0, Nat.two_pow_pos _⟩ = true :=
  fenceRows_encoded x.frame.metadata _ (x.key_pcRange index)
    (validRows_first (by rw [← (x.keyMatches key index).2]; omega))

/-- **The RV64I view of a committed key.** It has the frame's metadata, which is the key's, a
FENCE at each row below the key's extent, and two image words that span the key's image region.
Its digest is the digest of the view, not the key's; the transcript absorbs the key's digest, and
the cycle reduction reads no digest. A key with no row has no view: a trusted program's row 0 is
valid (`TrustedProgram.first`).
`crates/binary-jolt-verifier/src/key.rs::ProgramMetadata`,
`crates/binary-jolt-verifier/src/key.rs::ProgramMetadata::validate` -/
def keyProgram (nonempty : key.extent.toNat ≠ 0) : TrustedProgram where
  logKBytecode := x.frame.logKBytecode
  pcBase := x.frame.metadata.pcBase
  entryPc := x.frame.metadata.entryPc
  lowestAddress := x.frame.lowestAddress
  rows := fenceRows x.frame.metadata (validRows x.frame.logKBytecode x.frame.extent)
  image := keyImage key.imageStart key.logImageWords
  digest :=
    (fenceRows x.frame.metadata (validRows x.frame.logKBytecode x.frame.extent)).publicDigest
    x.frame.logKBytecode x.frame.metadata.pcBase x.frame.metadata.entryPc x.frame.lowestAddress
    (keyImage key.imageStart key.logImageWords)
  digest_eq := rfl
  dimension := x.frame.metadata.dimension
  sized := by simp [BytecodeRows.Sized, fenceRows]
  imageOk := keyImage_ok key.imageRange (x.key_imageInRam index) x.frame.ramFits
  pcRange := ⟨(x.key_pcRange index).aligned, (x.key_pcRange index).fits⟩
  entryAligned := x.frame.metadata.entryAligned
  encoded := (x.key_encoded index nonempty).1
  source := (x.key_encoded index nonempty).2.1
  first := (x.key_encoded index nonempty).2.2
  extent := x.frame.extent
  extent_eq := (x.key_rowsExtent index).symm

/-- **The RV64I view of a committed key is at the frame.** Its metadata is the frame's, its
FENCE rows end at the frame's extent, and its image region is the key's, which Rust's
`ImageOutsideRam` check placed inside RAM.
`crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::check_finish` -/
theorem keyProgram_atFrame (nonempty : key.extent.toNat ≠ 0) :
    ProgramAtFrame x.frame (x.keyProgram index nonempty) := by
  have range := key.imageRange
  have inRam := x.key_imageInRam index
  have fits : key.imageStart.toNat + 2 ^ key.logImageWords ≤ 2 ^ 64 := by
    have := x.frame.ramFits
    have := Nat.two_pow_pos (Tables.logKRam x.frame.widths)
    change _ ≤ 2 ^ Tables.logKRam x.frame.widths at inRam
    omega
  refine ⟨rfl, rfl, rfl, x.key_rowsExtent index, ?_⟩
  change imageStartOf _ (keyImage _ _) + 2 ^ logImageWordsOf (keyImage _ _) ≤ _
  rw [keyImage_start, keyImage_logWords range.1 fits]
  exact inRam

/-- **The admitted context of a full statement with a committed key, at its placement's
widths.** It is `placedContext` at the RV64I view of the key, so it exists for every
configuration. The premises are that the placement's widths pass the layout facts (`placed`)
and that the key has a row; the commitment bytes are an argument. Its widths and trace exponent
are the shape's (`placedContext_widths`, `placedContext_logT`).
`crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::pack_io`,
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::from_upstream` -/
def committedContext (nonempty : key.extent.toNat ≠ 0) (placed : PlacementLayoutFacts s)
    (commitment : ByteArray) : Verifier.Admitted :=
  x.placedContext (x.keyProgram index nonempty) (x.keyProgram_atFrame index nonempty) placed
    commitment

include x index in
/-- **Under `ap` a committed key has a row.** The instance puts the final PC's row below the
extent (`finalInText`), so the extent is not 0. Rust's `FinalPcPastExtent` check rejects every
final PC at an extent-0 key under `ap`.
`crates/binary-jolt-verifier/src/statement.rs::check_final_pc`,
`crates/binary-jolt-arith/src/bytecode/grid.rs::Grid::in_odd_tail` -/
theorem extent_pos_of_ap (ap : s.configuration.ap = true) : key.extent.toNat ≠ 0 := by
  have below := x.finalInText ap
  rw [(x.keyMatches key index).2]
  omega

/-- A committed key of the shape has a row. Rust permits a key with none
(`crates/binary-jolt-arith/src/bytecode/table.rs:94-96`); at such a key every witness satisfies
the full relation (`EmptyKey.lean`), so the context is needed only at keys with a row. -/
def KeyHasRow (s : Shape) : Prop :=
  ∀ key, s.index = .committed key → key.extent.toNat ≠ 0

/-- **The admitted context of a full statement in either program mode, at its placement's
widths.** A public program gives `publicContext`, and a committed key `committedContext`. The
premises are that the placement's widths pass the layout facts (`placed`) and that a committed
key has a row (`rows`).
`crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::pack_io`,
`crates/binary-jolt-verifier/src/stages/reduce/cycles/verify.rs::from_upstream` -/
def placedContextOf (placed : PlacementLayoutFacts s) (rows : KeyHasRow s)
    (commitment : ByteArray) : Verifier.Admitted :=
  match same : s.index, x.program with
  | .publicProgram, source => x.publicContext source placed commitment
  | .committed _, _ => x.committedContext same (rows _ same) placed commitment

variable (placed : PlacementLayoutFacts s) (rows : KeyHasRow s) (commitment : ByteArray)

/-- **The placed context has the shape's placement widths.** -/
theorem placedContextOf_widths :
    (x.placedContextOf placed rows commitment).widths = s.core.widths := by
  unfold placedContextOf
  split <;> rfl

/-- **The placed context has the shape's trace exponent.** -/
theorem placedContextOf_logT :
    (x.placedContextOf placed rows commitment).logT = s.logT := by
  unfold placedContextOf
  split <;> exact x.logT_toUInt8

end Instance

end BinaryJoltQed.Spec.Full.Epoch1
