// SPDX-License-Identifier: MIT
pragma solidity ^0.8.30;

/// @title The Kestrel opening verifier route, priced and deferred.
/// @notice The revealed and succinct modes commit the members' witness
///         under the flat-lattice MSIS commitment. An on-chain Kestrel
///         opening checks the MSIS product over the ring
///         `Z_q[Y]/(Y^128+1)` with `q = 2^64 - 59`: one NTT-sized
///         ring multiply per public row and one final norm comparison.
///         At the lane's scorecard shape (`kappa = 5`, 64 witness
///         columns) the EVM cost is dominated by the same carry-less
///         multiplies `F128.mul` prices (5,620 gas each measured), and
///         the route stays behind this interface until the settlement
///         decision (`specs/aggproof-ethereum-verification.md`)
///         prices it against the alternatives.
interface IKestrelOpeningVerifier {
    /// @notice Verify a flat-lattice MSIS opening against the statement
    ///         digest.
    /// @param statementRoot The statement digest tree's root.
    /// @param opening The Kestrel opening's proof bytes: the revealed
    ///        band, the challenge, and the response.
    /// @return accepted Whether the opening verifies.
    function verifyKestrelOpening(bytes32 statementRoot, bytes calldata opening)
        external
        view
        returns (bool accepted);
}
