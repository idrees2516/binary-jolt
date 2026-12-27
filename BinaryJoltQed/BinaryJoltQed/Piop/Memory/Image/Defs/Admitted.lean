import BinaryJoltQed.Piop.Memory.Image.Defs.Protocol

/-!
# Admitted shapes of the image batch

Rust admits an image batch only for some dimensions. With $m$ the number of word bits of the
image, it asks $2 \le m \le 26$, $m \le$ `log_K_ram` and `log_K_ram` $\le 32$. Its statement
check also asks that the image lie inside the RAM. `ImageShape` carries that last bound as `fits`.
This module states the other bounds as the predicate `ImageShape.Admitted`.

Every `ImageShape` has $m \ge 2$, since a row holds four words, and `fits` gives
$m \le$ `log_K_ram`. The Lean batch needs neither cap of $26$ and $32$. A later stage uses
`ImageShape.Admitted` to tie an `ImageShape` to the dimensions that Rust admits.

## Main definitions

* `ImageShape.ofDimensions`: the shape of Rust's dimensions $m \ge 2$, `log_K_ram` and `start`.
* `ImageShape.Admitted`: Rust's dimension bounds.

## Main statements

* `ImageShape.image_le_ram`: the bound $m \le$ `log_K_ram` follows from `fits`.
* `ImageShape.Admitted.start_lt`: an admitted start fits in Rust's `u64`.
-/

namespace BinaryJoltQed.Piop.Memory.Image

/-- **The shape of Rust's dimensions**: the RAM has $2^{\mathtt{logKRam}}$ words, the image has
$2^m$ words, and it starts at word address `start`.

How to read the Lean: the field `rowBits` is $m - 2$.
Why each premise: `hWords` is Rust's lower bound $m \ge 2$, so $m = 2 +$ `rowBits`. `fits` is
Rust's statement check that the image lies inside the RAM.
`crates/binary-jolt-verifier/src/statement.rs::CheckedInputs::check_finish`
(`ImageOutsideRam` check) -/
def ImageShape.ofDimensions (logKRam imageBits start : ℕ) (hWords : 2 ≤ imageBits)
    (fits : start + 2 ^ imageBits ≤ 2 ^ logKRam) : ImageShape where
  logKRam := logKRam
  rowBits := imageBits - 2
  start := start
  fits := by rwa [Nat.add_sub_cancel' hWords]

/-- **The shape of Rust's dimensions has $m$ word bits.** The two word bits and the row bits make
up the $m$ bits of a word offset. -/
theorem ImageShape.ofDimensions_imageBits (logKRam imageBits start : ℕ) (hWords : 2 ≤ imageBits)
    (fits : start + 2 ^ imageBits ≤ 2 ^ logKRam) :
    2 + (ImageShape.ofDimensions logKRam imageBits start hWords fits).rowBits = imageBits := by
  show 2 + (imageBits - 2) = imageBits
  omega

/-- **An admitted image shape**: the dimension bounds that Rust checks, with $m = 2 +$ `rowBits`
the number of word bits of the image.
* `image_le`: $m \le 26$, Rust's `MAX_LOG_IMAGE_WORDS`.
* `image_le_ram`: $m \le$ `log_K_ram`. It also follows from `fits` (`ImageShape.image_le_ram`).
* `ram_le`: `log_K_ram` $\le 32$, Rust's `MAX_LOG_K_RAM`.

Rust's lower bound $m \ge 2$ (`MIN_LOG_IMAGE_WORDS`) holds for every `ImageShape`.
`crates/binary-jolt-verifier/src/commitment.rs::check_image_words`,
`crates/binary-jolt-verifier/src/stages/memory/image/mod.rs::ImageInitEval::new`,
`crates/binary-jolt-verifier/src/proof.rs::ram_exponent_admitted` -/
structure ImageShape.Admitted (shape : ImageShape) : Prop where
  /-- The image has at most $2^{26}$ words. -/
  image_le : 2 + shape.rowBits ≤ 26
  /-- The image is no larger than the RAM. -/
  image_le_ram : 2 + shape.rowBits ≤ shape.logKRam
  /-- The RAM has at most $2^{32}$ words. -/
  ram_le : shape.logKRam ≤ 32

/-- **The image is no larger than the RAM**: $m \le$ `log_K_ram` follows from `fits`. Rust's
explicit check of this bound never fails once its region check passes. -/
theorem ImageShape.image_le_ram (shape : ImageShape) : 2 + shape.rowBits ≤ shape.logKRam := by
  exact (Nat.pow_le_pow_iff_right Nat.one_lt_two).1 (le_trans (Nat.le_add_left _ _) shape.fits)

/-- **Admission is the two upper bounds**: since `fits` gives $m \le$ `log_K_ram`, a shape is
admitted exactly when $m \le 26$ and `log_K_ram` $\le 32$. -/
theorem ImageShape.admitted_iff (shape : ImageShape) :
    shape.Admitted ↔ 2 + shape.rowBits ≤ 26 ∧ shape.logKRam ≤ 32 := by
  exact ⟨fun h => ⟨h.image_le, h.ram_le⟩, fun h => ⟨h.1, shape.image_le_ram, h.2⟩⟩

/-- **An admitted start fits in 64 bits**, as Rust's `image_start : u64` does. The RAM has at
most $2^{32}$ words, and the image starts inside it.
`crates/binary-jolt-verifier/src/key.rs::ProgramMetadata` (`image_start`) -/
theorem ImageShape.Admitted.start_lt {shape : ImageShape} (admitted : shape.Admitted) :
    shape.start < 2 ^ 64 := by
  have h1 := shape.fits
  have h2 : 2 ^ shape.logKRam ≤ 2 ^ 64 :=
    Nat.pow_le_pow_right (by norm_num) (by have := admitted.ram_le; omega)
  have h3 := Nat.two_pow_pos (2 + shape.rowBits)
  omega

end BinaryJoltQed.Piop.Memory.Image
