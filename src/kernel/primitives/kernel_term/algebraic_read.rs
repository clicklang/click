//! Algebraic read syntax retains the producer's state and common address.
//! SymbolicMemory selection and access evidence remain with the existing read producer.
use super::*;

impl KernelTerm {
    pub(crate) fn algebraic_read(
        ty: AlgebraicType,
        point: ProgramPoint,
        address: SharedAddress,
    ) -> Self {
        Self::intern(
            KernelType::Algebraic(ty),
            KernelTermNode::AlgebraicRead(KernelMemoryRead::new(point, address)),
        )
    }
}
