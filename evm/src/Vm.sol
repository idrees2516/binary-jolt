// SPDX-License-Identifier: MIT
pragma solidity ^0.8.24;

/// @dev The cheatcodes the EVM tests use, declared locally so `evm/` carries
///      no external dependency.
interface Vm {
    function readFile(string calldata path) external view returns (string memory);
    function parseJson(string calldata json, string calldata key) external pure returns (bytes memory);
    function parseUint(string calldata) external pure returns (uint256);
    function projectRoot() external view returns (string memory);
    function expectRevert() external;
    function expectRevert(bytes calldata revertData) external;
    function label(address account, string calldata label) external;
}
