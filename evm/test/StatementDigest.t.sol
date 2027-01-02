// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;

import {Test} from "./Test.sol";
import {StatementDigest} from "../src/StatementDigest.sol";

/// @notice The external shell the revert test needs: the library's
///         `require` fires inside the caller's own frame, and the
///         cheatcode's revert watcher needs one external call of depth
///         below the test's.
contract DigestShell {
    function digestOf(bytes32[] memory leaves) external pure returns (bytes32) {
        return StatementDigest.digest(leaves);
    }
}

/// @notice The statement digest tree against the Rust side's pinned
///         vectors: the leaf serialization the lane's own test pins
///         (`crates/binary-jolt-aggproof/tests/reducers.rs`), and the
///         two-leaf root an independent Keccak-256 computes.
contract StatementDigestTest is Test {
    event Gas(string op, uint256 gas);

    /// The leaf the Rust test pins: one claim, point coordinate
    /// 0x0102..0f10, value 0x1112..1f20.
    bytes32 internal constant LEAF_A =
        0x942ebf6039655f205a7a15e7399747df03862e6db83dfafd606f49f571dfbed1;

    /// The leaf of one claim with point coordinate 0x2122..2f30 and
    /// value 0x3132..3f40 — an independent Keccak-256's computation.
    bytes32 internal constant LEAF_B =
        0x578d3503decd9a1967b24af17cf8844fd8bf0a9ee08af3e87fee08977068f3f8;

    /// The two-leaf root: keccak256(LEAF_A || LEAF_B).
    bytes32 internal constant ROOT_AB =
        0xf6758fae2c59b9053b4dcb56c1d6e0d76479e3cb181d27f2f788b4341eff3280;

    function test_LeafMatchesTheRustPinnedVector() public view {
        bytes32[] memory words = new bytes32[](2);
        words[0] = bytes32(uint256(0x0102030405060708090A0B0C0D0E0F10));
        words[1] = bytes32(uint256(0x1112131415161718191A1B1C1D1E1F20));
        bytes32 got = StatementDigest.leaf(1, words);
        require(got == LEAF_A, "the pinned leaf");
    }

    function test_LeafBindsEveryWord() public view {
        bytes32[] memory words = new bytes32[](2);
        words[0] = bytes32(uint256(0x0102030405060708090A0B0C0D0E0F10));
        words[1] = bytes32(uint256(0x1112131415161718191A1B1C1D1E1F20));
        words[1] = bytes32(uint256(uint256(words[1]) ^ 1));
        require(StatementDigest.leaf(1, words) != LEAF_A, "a flipped value bit");
    }

    function test_SingleLeafIsItsOwnRoot() public view {
        bytes32[] memory leaves = new bytes32[](1);
        leaves[0] = LEAF_A;
        require(StatementDigest.digest(leaves) == LEAF_A, "single leaf");
    }

    function test_TwoLeafRoot() public view {
        bytes32[] memory leaves = new bytes32[](2);
        leaves[0] = LEAF_A;
        leaves[1] = LEAF_B;
        require(StatementDigest.digest(leaves) == ROOT_AB, "two-leaf root");
    }

    function test_LeafCountMustBatch() public {
        bytes32[] memory leaves = new bytes32[](3);
        leaves[0] = LEAF_A;
        leaves[1] = LEAF_B;
        leaves[2] = LEAF_A;
        DigestShell shell = new DigestShell();
        vm.expectRevert("leaf count");
        shell.digestOf(leaves);
    }

    function test_LeafGas() public {
        bytes32[] memory words = new bytes32[](2);
        words[0] = bytes32(uint256(0x0102030405060708090A0B0C0D0E0F10));
        words[1] = bytes32(uint256(0x1112131415161718191A1B1C1D1E1F20));
        uint256 start = gasleft();
        StatementDigest.leaf(1, words);
        emit Gas("StatementDigest.leaf (1 claim, 2 words)", start - gasleft());

        bytes32[] memory leaves = new bytes32[](2);
        leaves[0] = LEAF_A;
        leaves[1] = LEAF_B;
        start = gasleft();
        StatementDigest.digest(leaves);
        emit Gas("StatementDigest.digest (2 leaves)", start - gasleft());
    }
}
