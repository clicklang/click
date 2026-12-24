//! Operations on one rigid unsigned type. They are typed logical
//! applications, so substitution, congruence, and packages use the same
//! argument and result identities as every other pure application.
//! Concrete instantiation selects ordinary machine operators instead.
use crate::kernel::{AlgebraicType, KernelType, PureFunctionSignature};

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Operator {
    Literal,
    Observe,
    Add,
    Subtract,
    Multiply,
}

impl Operator {
    /// The prefix contains a slash, which cannot occur in a Click
    /// declaration. Keep the parameter even on nullary projections.
    const PREFIX: &str = "$uintn/";

    fn tag(self) -> &'static str {
        match self {
            Self::Literal => "literal",
            Self::Observe => "observe",
            Self::Add => "add",
            Self::Subtract => "subtract",
            Self::Multiply => "multiply",
        }
    }

    pub fn from_name(name: &str) -> Option<(Self, &str)> {
        let (tag, parameter) = name.strip_prefix(Self::PREFIX)?.split_once('/')?;
        let op = match tag {
            "literal" => Self::Literal,
            "observe" => Self::Observe,
            "add" => Self::Add,
            "subtract" => Self::Subtract,
            "multiply" => Self::Multiply,
            _ => return None,
        };
        Some((op, parameter))
    }

    pub fn signature(self, parameter: &str) -> Result<PureFunctionSignature, String> {
        let word = KernelType::Algebraic(AlgebraicType::parameter(parameter.to_owned()));
        let (parameters, result) = match self {
            Self::Literal => (vec![KernelType::Integer], word),
            Self::Observe => (vec![word], KernelType::Integer),
            Self::Add | Self::Subtract | Self::Multiply => (vec![word.clone(), word.clone()], word),
        };
        PureFunctionSignature::new(
            format!("{}{}/{parameter}", Self::PREFIX, self.tag()),
            parameters,
            result,
        )
    }
}
