import BinaryJoltQed.Piop.Integer.Defs.PrimeSampler

/-!
# The raw draws of the prime sampler have two values

The challenge of a sampled prime is the tuple of raw 128-bit draws the sampler may read.
Round-by-round statements need each challenge type to have at least two values.

## Main results

* The instance `Nontrivial RawDraws`.
-/

namespace BinaryJoltQed.Piop.Integer

/-- The raw draws of the prime sampler take at least two values: the all-zero and the all-one
tuples differ. `crates/binary-jolt-verifier/src/bitz/prime/sampler.rs::sample` -/
instance : Nontrivial RawDraws :=
  ⟨⟨fun _ => ⟨0, Nat.two_pow_pos 128⟩, fun _ => ⟨1, Nat.one_lt_two_pow (by decide)⟩,
    fun same => Nat.zero_ne_one (congrArg Fin.val (congrFun same ⟨0, by decide⟩))⟩⟩

end BinaryJoltQed.Piop.Integer
