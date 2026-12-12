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
    use CompareRelation::{
        Equal, GreaterEqual as Ge, GreaterThan as Gt, LessEqual as Le, LessThan as Lt,
    };
    use MachineIntegerType::{Int32, UInt32};

    if condition_polarity_equivalent(left, right) {
        return true;
    }
    let (
        Proposition::ConditionIs(left_condition, left_value),
        Proposition::ConditionIs(right_condition, right_value),
    ) = (left, right)
    else {
        return false;
    };

    match (
        left_condition.producer_view().comparison(),
        right_condition.producer_view().comparison(),
    ) {
        (
            Some((left_format @ (Int32 | UInt32), left_relation, [a, b])),
            Some((right_format @ (Int32 | UInt32), right_relation, [c, d])),
        ) => {
            let same = |x: crate::kernel::MachineOperandView<'_>,
                        y: crate::kernel::MachineOperandView<'_>| {
                x.same_predicate_operand(y)
            };
            return match (left_relation, right_relation) {
                (Equal, Equal) => same(a, d) && same(b, c) && left_value == right_value,
                // A complemented or reversed order must keep its signedness.
                _ if left_format != right_format => false,
                (Lt, Ge) | (Ge, Lt) | (Le, Gt) | (Gt, Le) => {
                    same(a, c) && same(b, d) && left_value != right_value
                }
                (Lt, Gt) | (Gt, Lt) | (Le, Ge) | (Ge, Le) => {
                    same(a, d) && same(b, c) && left_value == right_value
                }
                _ => false,
            };
        }
        (None, None) if left_value == right_value => {}
        _ => return false,
    }

    let left = left_condition.operand_view();
    let right = right_condition.operand_view();
    if let (Some([a, b]), Some([c, d])) = (
        left.written_offset_operands(),
        right.written_offset_operands(),
    ) {
        return a == d && b == c;
    }
    matches!((left.written_address_operands(), right.written_address_operands()),
        (Some([a,b]), Some([c,d])) if a == d && b == c)
}
