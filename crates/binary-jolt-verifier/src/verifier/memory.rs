pub(super) mod stream;
use crate::advice::{self, AdviceRegion};
use crate::continuation::{self, Requests};
use crate::stages::{
    memory::{
        bytecode::{self as memory_bytecode, verify::HaltEndpoint},
        image as memory_image, prefix as memory_prefix,
        read::{self as memory_read, verify::VerifiedRead},
        value::{self as memory_value, verify::AdvisedRam},
    },
    reduce::cycles::{columns::ColumnsClaim, family::TensorClaim},
    reduce::ports::{LateInputs, PortEndpoint},
};
use jolt_field::F128;

pub(super) struct Memory<V = F128> {
    pub(super) read: memory_read::Output<V>,
    pub(super) image: Option<memory_image::Output<V>>,
    pub(super) value: memory_value::Output<V>,
    pub(super) bytecode: memory_bytecode::Output<V>,
    pub(super) requests: Requests,
    pub(super) binary: Option<Vec<TensorClaim<V>>>,
    pub(super) ports: Option<Vec<PortEndpoint<V>>>,
    pub(super) advice_eval: Option<(V, ColumnsClaim<V>)>,
    pub(super) endpoint: Option<HaltEndpoint<V>>,
    pub(super) prefix: Option<AdviceRegion>,
}
