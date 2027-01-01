// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

import {Vm} from "../src/Vm.sol";

/// @dev A minimal test base: the `vm` cheatcode handle and the fixture
///      reader, without forge-std. A fixture's numeric arrays are one hex
///      string of 16-byte big-endian words behind a count word (forge encodes
///      a 32-byte hex string as a `uint256`, so the generator pads every
///      array to three words); `_fixture` returns the words.
abstract contract Test {
    Vm internal constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));

    function _fixture(string memory name, string memory key) internal view returns (bytes memory words) {
        bytes memory raw = abi.decode(
            vm.parseJson(vm.readFile(string.concat(vm.projectRoot(), "/test/fixtures/", name, ".json")), key),
            (bytes)
        );
        words = new bytes(_at(raw, 0) * 16);
        for (uint256 i = 0; i < words.length; i++) {
            words[i] = raw[16 + i];
        }
    }

    function _count(bytes memory words) internal pure returns (uint256) {
        return words.length / 16;
    }

    function _at(bytes memory words, uint256 index) internal pure returns (uint256 value) {
        uint256 base = index * 16;
        for (uint256 i = 0; i < 16; i++) {
            value = (value << 8) | uint8(words[base + i]);
        }
    }
}
