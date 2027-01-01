// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

/// @title GF(2^128) arithmetic for on-chain verification.
/// @notice Elements are polynomials over GF(2) modulo
///         `X^128 + X^7 + X^2 + X + 1` in the polynomial basis — bit `i`
///         is the coefficient of `X^i` — the fork's `F128` (the GHASH
///         modulus `0x87`). Addition is XOR. The product is a carry-less
///         product assembled from integer multiplications on bit-sliced
///         operands, the EVM form of the trick the fork's Lean spike
///         (`BinaryJoltQed/ExecSpike/Ghash.lean`, after BearSSL's
///         `ghash_ctmul64`) uses on 64-bit limbs: eight slices per operand
///         (the bits at positions congruent to `i` modulo 8), sixty-four
///         products. In a product, every byte slot counts the bit pairs
///         landing there — at most 128, seven bits — and a count's spill
///         never reaches the next slot's parity bit, which the slice masks
///         keep.
library F128 {
    uint256 internal constant MASK128 = (1 << 128) - 1;

    /// @notice Field addition.
    function add(uint256 a, uint256 b) internal pure returns (uint256) {
        return a ^ b;
    }

    /// @notice Field multiplication.
    function mul(uint256 a, uint256 b) internal pure returns (uint256 result) {
        assembly ("memory-safe") {
            let m0 := 0x0101010101010101010101010101010101010101010101010101010101010101
            let m1 := 0x0202020202020202020202020202020202020202020202020202020202020202
            let m2 := 0x0404040404040404040404040404040404040404040404040404040404040404
            let m3 := 0x0808080808080808080808080808080808080808080808080808080808080808
            let m4 := 0x1010101010101010101010101010101010101010101010101010101010101010
            let m5 := 0x2020202020202020202020202020202020202020202020202020202020202020
            let m6 := 0x4040404040404040404040404040404040404040404040404040404040404040
            let m7 := 0x8080808080808080808080808080808080808080808080808080808080808080
            let a0 := and(a, m0)
            let a1 := and(a, m1)
            let a2 := and(a, m2)
            let a3 := and(a, m3)
            let a4 := and(a, m4)
            let a5 := and(a, m5)
            let a6 := and(a, m6)
            let a7 := and(a, m7)
            let b0 := and(b, m0)
            let b1 := and(b, m1)
            let b2 := and(b, m2)
            let b3 := and(b, m3)
            let b4 := and(b, m4)
            let b5 := and(b, m5)
            let b6 := and(b, m6)
            let b7 := and(b, m7)
            // z_k sums the products whose slices add to k.
            let z0 := mul(a0, b0)
            let z1 := xor(mul(a0, b1), mul(a1, b0))
            let z2 := xor(xor(mul(a0, b2), mul(a1, b1)), mul(a2, b0))
            let z3 := xor(xor(xor(mul(a0, b3), mul(a1, b2)), mul(a2, b1)), mul(a3, b0))
            let z4 := xor(
                xor(xor(xor(mul(a0, b4), mul(a1, b3)), mul(a2, b2)), mul(a3, b1)),
                mul(a4, b0)
            )
            let z5 := xor(
                xor(xor(xor(xor(mul(a0, b5), mul(a1, b4)), mul(a2, b3)), mul(a3, b2)), mul(a4, b1)),
                mul(a5, b0)
            )
            let z6 := xor(
                xor(
                    xor(xor(xor(xor(mul(a0, b6), mul(a1, b5)), mul(a2, b4)), mul(a3, b3)), mul(a4, b2)),
                    mul(a5, b1)
                ),
                mul(a6, b0)
            )
            let z7 := xor(
                xor(
                    xor(
                        xor(xor(xor(xor(mul(a0, b7), mul(a1, b6)), mul(a2, b5)), mul(a3, b4)), mul(a4, b3)),
                        mul(a5, b2)
                    ),
                    xor(mul(a6, b1), mul(a7, b0))
                ),
                0
            )
            let z8 := xor(
                xor(
                    xor(xor(xor(mul(a1, b7), mul(a2, b6)), mul(a3, b5)), mul(a4, b4)),
                    xor(mul(a5, b3), mul(a6, b2))
                ),
                mul(a7, b1)
            )
            let z9 := xor(
                xor(xor(xor(mul(a2, b7), mul(a3, b6)), mul(a4, b5)), mul(a5, b4)),
                xor(mul(a6, b3), mul(a7, b2))
            )
            let z10 := xor(
                xor(xor(mul(a3, b7), mul(a4, b6)), mul(a5, b5)),
                xor(mul(a6, b4), mul(a7, b3))
            )
            let z11 := xor(
                xor(mul(a4, b7), mul(a5, b6)),
                xor(mul(a6, b5), mul(a7, b4))
            )
            let z12 := xor(xor(mul(a5, b7), mul(a6, b6)), mul(a7, b5))
            let z13 := xor(mul(a6, b7), mul(a7, b6))
            let z14 := mul(a7, b7)
            // The 256-bit carry-less product.
            let p := xor(
                xor(
                    xor(xor(xor(xor(and(z0, m0), and(z1, m1)), and(z2, m2)), and(z3, m3)), and(z4, m4)),
                    and(z5, m5)
                ),
                xor(
                    xor(xor(xor(and(z6, m6), and(z7, m7)), and(z8, m0)), and(z9, m1)),
                    xor(xor(xor(and(z10, m2), and(z11, m3)), and(z12, m4)), xor(and(z13, m5), and(z14, m6)))
                )
            )
            // X^128 = X^7 + X^2 + X + 1: fold the high half down, then the
            // seven bits that fold past 128.
            let lo := and(p, MASK128)
            let hi := shr(128, p)
            let t := xor(xor(xor(hi, shl(1, hi)), shl(2, hi)), shl(7, hi))
            let o := shr(128, t)
            let red := xor(xor(xor(o, shl(1, o)), shl(2, o)), shl(7, o))
            result := and(xor(xor(lo, t), red), MASK128)
        }
    }

    /// @notice The reduction of a 256-bit polynomial over GF(2) by
    ///         `X^128 = X^7 + X^2 + X + 1`: the high half folds down once,
    ///         then the seven bits that fold past 128.
    function reduce256(uint256 p) internal pure returns (uint256 result) {
        assembly ("memory-safe") {
            let lo := and(p, MASK128)
            let hi := shr(128, p)
            let t := xor(xor(xor(hi, shl(1, hi)), shl(2, hi)), shl(7, hi))
            let o := shr(128, t)
            let red := xor(xor(xor(o, shl(1, o)), shl(2, o)), shl(7, o))
            result := and(xor(xor(lo, t), red), MASK128)
        }
    }

    /// @notice Squaring is linear over GF(2): every bit lands two places
    ///         up. The six-step spread interleaves the operand's bits with
    ///         zeros before the reduction.
    function square(uint256 a) internal pure returns (uint256) {
        uint256 p;
        assembly ("memory-safe") {
            p := and(or(a, shl(64, a)), 0x0000000000000000FFFFFFFFFFFFFFFF0000000000000000FFFFFFFFFFFFFFFF)
            p := and(or(p, shl(32, p)), 0x00000000FFFFFFFF00000000FFFFFFFF00000000FFFFFFFF00000000FFFFFFFF)
            p := and(or(p, shl(16, p)), 0x0000FFFF0000FFFF0000FFFF0000FFFF0000FFFF0000FFFF0000FFFF0000FFFF)
            p := and(or(p, shl(8, p)), 0x00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF00FF)
            p := and(or(p, shl(4, p)), 0x0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F0F)
            p := and(or(p, shl(2, p)), 0x3333333333333333333333333333333333333333333333333333333333333333)
            p := and(or(p, shl(1, p)), 0x5555555555555555555555555555555555555555555555555555555555555555)
        }
        return reduce256(p);
    }

    /// @notice `a^(2^n)` for `n` below 128.
    function pow2(uint256 a, uint256 n) internal pure returns (uint256 r) {
        r = a;
        for (uint256 i = 0; i < n; i++) {
            r = square(r);
        }
    }

    /// @notice Multiplicative inverse: `a^(2^128 - 2)`, the square of
    ///         `a^(2^127 - 1)`, built along `h_(i+j) = h_i^(2^j) · h_j` for
    ///         `h_k = a^(2^k - 1)`.
    function inverse(uint256 a) internal pure returns (uint256) {
        uint256 h1 = a;
        uint256 h2 = mul(pow2(h1, 1), h1);
        uint256 h3 = mul(pow2(h2, 1), h1);
        uint256 h4 = mul(pow2(h2, 2), h2);
        uint256 h7 = mul(pow2(h4, 3), h3);
        uint256 h8 = mul(pow2(h4, 4), h4);
        uint256 h15 = mul(pow2(h8, 7), h7);
        uint256 h16 = mul(pow2(h8, 8), h8);
        uint256 h31 = mul(pow2(h16, 15), h15);
        uint256 h32 = mul(pow2(h16, 16), h16);
        uint256 h63 = mul(pow2(h32, 31), h31);
        uint256 h64 = mul(pow2(h32, 32), h32);
        uint256 h127 = mul(pow2(h64, 63), h63);
        return square(h127);
    }
}
