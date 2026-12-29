#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[repr(C)]
pub(crate) struct PrimeWord {
    pub lo: u64,
    pub hi: u64,
}

impl PrimeWord {
    pub(crate) const fn new(value: u128) -> Self {
        Self {
            lo: value as u64,
            hi: (value >> 64) as u64,
        }
    }
}
