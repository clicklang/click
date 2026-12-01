use super::*;
use crate::kernel::{CompareRelation, MachineIntegerType};

/// Compares branch facts, both lowered at the branch's own point. In
/// addition to the kernel's canonical forms, accept the
/// ordinary complementary and operand-reversed forms of 32-bit order
/// comparisons, signed or `uint32` (for example, `!(a < b)` and `a >= b`).
pub(in crate::surface::proof) fn path_condition_equivalent(
    left: &Proposition,
    right: &Proposition,
) -> bool {
    fn signed_order_equivalent(left: &Proposition, right: &Proposition) -> bool {
        let (
            Proposition::ConditionIs(left_condition, left_value),
            Proposition::ConditionIs(right_condition, right_value),
        ) = (left, right)
        else {
            return false;
        };
        use CompareRelation::{
            GreaterEqual as Ge, GreaterThan as Gt, LessEqual as Le, LessThan as Lt,
        };
        let (
            OldConditionTerm::Compare {
                format: left_format @ (MachineIntegerType::Int32 | MachineIntegerType::UInt32),
                relation: left_relation,
                left,
                right,
            },
            OldConditionTerm::Compare {
                format: right_format,
                relation: right_relation,
                left: other_left,
                right: other_right,
            },
        ) = (left_condition.old_form(), right_condition.old_form())
        else {
            return false;
        };
        // An order compares in one signedness: a `uint32` order is never a
        // signed one.
        if left_format != right_format {
            return false;
        }
        match (left_relation, right_relation) {
            (Lt, Ge) | (Ge, Lt) | (Le, Gt) | (Gt, Le) => {
                left == other_left && right == other_right && left_value != right_value
            }
            (Lt, Gt) | (Gt, Lt) | (Le, Ge) | (Ge, Le) => {
                left == other_right && right == other_left && left_value == right_value
            }
            _ => false,
        }
    }

    fn symmetric_equality_equivalent(left: &Proposition, right: &Proposition) -> bool {
        let (
            Proposition::ConditionIs(left_condition, left_value),
            Proposition::ConditionIs(right_condition, right_value),
        ) = (left, right)
        else {
            return false;
        };
        if left_value != right_value {
            return false;
        }
        match (left_condition.old_form(), right_condition.old_form()) {
            (
                OldConditionTerm::Compare {
                    format: MachineIntegerType::Int32 | MachineIntegerType::UInt32,
                    relation: CompareRelation::Equal,
                    left,
                    right,
                },
                OldConditionTerm::Compare {
                    format: MachineIntegerType::Int32 | MachineIntegerType::UInt32,
                    relation: CompareRelation::Equal,
                    left: other_left,
                    right: other_right,
                },
            ) => left == other_right && right == other_left,
            (
                OldConditionTerm::AddressOffsetEqual(left, right),
                OldConditionTerm::AddressOffsetEqual(other_left, other_right),
            ) => left == other_right && right == other_left,
            (
                OldConditionTerm::AddressEqual(left, right),
                OldConditionTerm::AddressEqual(other_left, other_right),
            ) => left == other_right && right == other_left,
            _ => false,
        }
    }

    if condition_polarity_equivalent(left, right)
        || signed_order_equivalent(left, right)
        || symmetric_equality_equivalent(left, right)
    {
        return true;
    }
    false
}
