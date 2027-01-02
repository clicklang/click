//! Read kinds that preservation compares, and the resource field a
//! preservation goal selected.
use super::*;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub(in crate::kernel) enum ReadType {
    Pointer(ProgramType),
    Abstract(u32),
    Boolean,
    IntegerAddress,
    Integer(MachineIntegerType),
}

impl ReadType {
    /// The read's kind as a refusal names it.
    pub(in crate::kernel) fn describe(self) -> &'static str {
        match self {
            Self::Pointer(_) => "pointer",
            Self::Abstract(_) => "abstract",
            Self::Boolean => "bool",
            Self::IntegerAddress => "integer address",
            Self::Integer(format) => format.name(),
        }
    }

    pub(in crate::kernel) fn bytes(self) -> u32 {
        match self {
            Self::Pointer(_) | Self::IntegerAddress => C_POINTER_BYTE_WIDTH,
            Self::Abstract(bytes) => bytes,
            Self::Boolean => 1,
            Self::Integer(format) => format.program_type().byte_width(),
        }
    }
}

/// The field proposed to the preservation rule. It conveys no authority.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FieldSelection {
    pub(crate) identity: InstanceId,
    pub(crate) index: usize,
}

impl FieldSelection {
    /// An untrusted candidate from a resolved resource projection. The
    /// preservation rule checks the identity, both field values and goal.
    pub fn new(identity: InstanceId, index: usize) -> Self {
        Self { identity, index }
    }
}
