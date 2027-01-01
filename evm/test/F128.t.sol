// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Test} from "./Test.sol";
import {F128} from "../src/F128.sol";

/// @notice GF(2^128) against the fork's vectors: the Rust products the Lean
///         `Tests/Field.lean` pins (each cross-checked by an independent
///         bit-serial reference when the fixture was made), the reference's
///         own edge and random products, and inverses.
contract F128Test is Test {
    using F128 for uint256;

    event Gas(string op, uint256 gas);

    function test_Products() public view {
        bytes memory products = _fixture("f128", ".products");
        require(_count(products) % 3 == 0, "fixture shape");
        for (uint256 i = 0; i < _count(products); i += 3) {
            uint256 a = _at(products, i);
            uint256 b = _at(products, i + 1);
            uint256 c = _at(products, i + 2);
            require(a.mul(b) == c, "product mismatch");
            require(b.mul(a) == c, "commutativity");
        }
    }

    function test_SquaresAreProducts() public view {
        bytes memory products = _fixture("f128", ".products");
        for (uint256 i = 0; i < _count(products); i += 21) {
            uint256 a = _at(products, i);
            require(a.square() == a.mul(a), "square mismatch");
        }
    }

    function test_Inverses() public view {
        bytes memory inverses = _fixture("f128", ".inverses");
        for (uint256 i = 0; i < _count(inverses); i += 2) {
            uint256 a = _at(inverses, i);
            uint256 inverse = _at(inverses, i + 1);
            require(a.inverse() == inverse, "inverse mismatch");
            require(a.mul(inverse) == 1, "a * a^-1 != 1");
        }
    }

    function test_Gas() public {
        bytes memory products = _fixture("f128", ".products");
        uint256 a = _at(products, 0);
        uint256 b = _at(products, 1);
        uint256 g0 = gasleft();
        uint256 c = a.mul(b);
        uint256 g1 = gasleft();
        c ^= a.square();
        uint256 g2 = gasleft();
        c ^= a.inverse();
        uint256 g3 = gasleft();
        emit Gas("mul", g0 - g1);
        emit Gas("square", g1 - g2);
        emit Gas("inverse", g2 - g3);
        require(c != 0);
    }
}
