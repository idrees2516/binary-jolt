use super::{
    malformed, BinaryJoltProverError, BitsCommitmentScheme, CheckedInputs, HostedProver, Shape,
};

impl Shape {
    pub(crate) fn validate_hosted_bytecode<S: BitsCommitmentScheme>(
        &self,
        checked: &CheckedInputs<'_, S>,
        members: &[Box<dyn HostedProver>],
    ) -> Result<(), BinaryJoltProverError> {
        self.memory_layouts()
            .record_bytecode
            .as_ref()
            .ok_or_else(malformed)?
            .validate(checked, members)
    }
}
