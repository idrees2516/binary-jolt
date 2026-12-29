#[path = "tree/joint/abi.rs"]
mod abi;
pub(crate) mod batch;
pub(crate) use self::abi::{AbsenceReceipt, BridgeExit, RegistrationReceipt};
