//! Operations on one rigid unsigned type. They are typed logical
//! applications, so substitution, congruence, and packages use the same
//! argument and result identities as every other pure application.
//! Concrete instantiation selects ordinary machine operators instead.
use crate::kernel::{AlgebraicType, KernelType, PureFunctionSignature};

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Operator {
    Bits,
    Modulus,
    Max,
    Exact,
    Wrap,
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
            Self::Bits => "bits",
            Self::Modulus => "modulus",
            Self::Max => "max",
            Self::Exact => "exact",
            Self::Wrap => "wrap",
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
            "bits" => Self::Bits,
            "modulus" => Self::Modulus,
            "max" => Self::Max,
            "exact" => Self::Exact,
            "wrap" => Self::Wrap,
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
            Self::Bits | Self::Modulus | Self::Max => (Vec::new(), KernelType::Integer),
            Self::Exact | Self::Wrap | Self::Literal => (vec![KernelType::Integer], word),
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

/// Check a concrete Euclidean residue in the written expression, without
/// consulting facts. For M = 2^W the inner truncating remainder lies in
/// [1-M, M-1]. Adding M gives [1, 2M-1], so the outer remainder is in
/// [0, M-1]. A different modulus, sign, operand order or operator declines.
pub(in crate::kernel) fn canonical_residue(
    destination: crate::kernel::MachineIntegerType,
    operand: &crate::kernel::KernelTerm,
) -> bool {
    use crate::kernel::{KernelIntegerOperator as Op, KernelTerm, KernelTermNode as Node};
    fn pair(root: &KernelTerm, op: Op) -> Option<(&KernelTerm, &KernelTerm)> {
        let Node::IntegerOperation {
            operator,
            arguments,
        } = root.node()
        else {
            return None;
        };
        let [a, b] = arguments.as_slice() else {
            return None;
        };
        (*operator == op).then_some((a, b))
    }
    !destination.is_signed()
        && matches!(
            pair(operand, Op::TruncatingRemainder),
            Some((sum, modulus)) if matches!(modulus.node(), Node::IntegerLiteral(n)
                if *n == (num_bigint::BigInt::from(1) << destination.bits()))
                && matches!(pair(sum, Op::Add), Some((inner, addend)) if addend == modulus
                    && matches!(pair(inner, Op::TruncatingRemainder), Some((_, d)) if d == modulus))
        )
}

#[cfg(test)]
mod tests {
    use super::canonical_residue;
    use crate::kernel::{
        KernelIntegerOperator as Op, KernelTerm, KernelType, MachineIntegerType as Format,
        Variable, VerificationSession,
    };

    #[test]
    fn only_the_full_residue_at_the_destination_width_supplies_a_range_proof() {
        let _session = VerificationSession::enter();
        let n = KernelTerm::variable(KernelType::Integer, Variable(104));
        let whole = |n: i32| KernelTerm::integer_literal(n.into());
        let rem =
            |x, y| KernelTerm::integer_operation(Op::TruncatingRemainder, vec![x, y]).unwrap();
        let residue = |inner, offset, outer| {
            let signed = rem(n.clone(), whole(inner));
            let positive =
                KernelTerm::integer_operation(Op::Add, vec![signed, whole(offset)]).unwrap();
            rem(positive, whole(outer))
        };
        let valid = residue(256, 256, 256);
        assert!(canonical_residue(Format::UInt8, &valid));
        assert!(!canonical_residue(Format::Int8, &valid));
        assert!(!canonical_residue(
            Format::UInt8,
            &rem(n.clone(), whole(256))
        ));
        for (inner, offset, outer) in [(512, 256, 256), (256, -256, 256), (256, 256, 512)] {
            assert!(!canonical_residue(
                Format::UInt8,
                &residue(inner, offset, outer)
            ));
        }
    }
}
