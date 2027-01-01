// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Test} from "./Test.sol";
import {KeccakF} from "../src/KeccakF.sol";

/// @notice Keccak-f[1600] against the Keccak team's intermediate values the
///         fork pins (`crates/binary-jolt-keccak/tests/vectors`): the zero
///         zero state, then that output once and twice more.
contract KeccakFTest is Test {
    event Gas(string op, uint256 gas);

    function test_IntermediateValues() public view {
        bytes memory lanes = _fixture("keccakf_zero", ".lanes");
        uint256 count = _count(lanes) / 25;
        require(count == 3, "fixture shape");
        uint256[25] memory state;
        for (uint256 round = 1; round < count; round++) {
            KeccakF.permute(state);
            for (uint256 i = 0; i < 25; i++) {
                require(state[i] == _at(lanes, round * 25 + i), "lane mismatch");
            }
        }
    }

    function test_MemoryLayoutIsLanes() public pure {
        // The permutation reads the array's elements as 32-byte memory
        // slots, so a fixed memory array must have no length prefix.
        uint256[25] memory state;
        state[0] = 0x1234;
        assembly ("memory-safe") {
            if iszero(eq(mload(state), 0x1234)) { invalid() }
        }
        KeccakF.permute(state);
    }

    function test_Gas() public {
        uint256[25] memory state;
        uint256 before = gasleft();
        KeccakF.permute(state);
        emit Gas("permute", before - gasleft());
    }
}
