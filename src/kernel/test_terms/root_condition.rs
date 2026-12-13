//! Machine comparisons over roots, named after the old `StoredConditionTerm`
//! constructors that take written words. Each calls the view-based
//! constructor the old one forwards to, so it builds the same condition the
//! old constructor builds from the written words these roots retain.

use crate::kernel::{
    CompareRelation, KernelTerm, MachineIntegerType, MachineOperandView as View,
    StoredConditionTerm,
};

fn word32(
    format: MachineIntegerType,
    relation: CompareRelation,
    left: KernelTerm,
    right: KernelTerm,
) -> StoredConditionTerm {
    StoredConditionTerm::word32_compare_views(
        format,
        relation,
        [View::Shared(&left), View::Shared(&right)],
    )
}

macro_rules! word32_comparisons {
    ($($name:ident => $format:ident $relation:ident;)*) => {$(
        pub(crate) fn $name(left: KernelTerm, right: KernelTerm) -> StoredConditionTerm {
            word32(MachineIntegerType::$format, CompareRelation::$relation, left, right)
        }
    )*};
}

word32_comparisons! {
    int32_equal => Int32 Equal;
    signed_less_than => Int32 LessThan;
    signed_less_equal => Int32 LessEqual;
    signed_greater_than => Int32 GreaterThan;
    signed_greater_equal => Int32 GreaterEqual;
    uint32_equal => UInt32 Equal;
    unsigned_less_than => UInt32 LessThan;
    unsigned_less_equal => UInt32 LessEqual;
    unsigned_greater_than => UInt32 GreaterThan;
    unsigned_greater_equal => UInt32 GreaterEqual;
}

/// 64-bit equality reads no sign.
pub(crate) fn int64_equal(left: KernelTerm, right: KernelTerm) -> StoredConditionTerm {
    StoredConditionTerm::word64_equal_views([View::Shared(&left), View::Shared(&right)])
}

/// 64-bit equality reads no sign: [`int64_equal`].
pub(crate) fn uint64_equal(left: KernelTerm, right: KernelTerm) -> StoredConditionTerm {
    int64_equal(left, right)
}

macro_rules! word64_orders {
    ($($name:ident => $constructor:ident $relation:ident;)*) => {$(
        pub(crate) fn $name(left: KernelTerm, right: KernelTerm) -> StoredConditionTerm {
            StoredConditionTerm::$constructor(
                CompareRelation::$relation,
                View::Shared(&left),
                View::Shared(&right),
            )
        }
    )*};
}

word64_orders! {
    int64_signed_less_than => signed_word64_order_views LessThan;
    int64_signed_less_equal => signed_word64_order_views LessEqual;
    int64_signed_greater_than => signed_word64_order_views GreaterThan;
    int64_signed_greater_equal => signed_word64_order_views GreaterEqual;
    uint64_less_than => unsigned_word64_order_views LessThan;
    uint64_less_equal => unsigned_word64_order_views LessEqual;
    uint64_greater_than => unsigned_word64_order_views GreaterThan;
    uint64_greater_equal => unsigned_word64_order_views GreaterEqual;
}

/// The comparison kept as written, without evaluating it: the condition
/// `StoredConditionTerm::from_written_machine_comparison` builds, over roots.
pub(crate) fn written_comparison(
    format: MachineIntegerType,
    relation: CompareRelation,
    [left, right]: [&KernelTerm; 2],
) -> StoredConditionTerm {
    StoredConditionTerm::written_machine_comparison(
        format,
        relation,
        [View::Shared(left), View::Shared(right)],
    )
}

/// Whether `left op right` overflows at `format`, folding two literals as
/// `StoredConditionTerm::machine_overflows` folds them.
pub(crate) fn overflows(
    format: MachineIntegerType,
    op: crate::kernel::OverflowOperation,
    left: &KernelTerm,
    right: &KernelTerm,
) -> StoredConditionTerm {
    let [left, right] = [left, right].map(View::Shared);
    if let [Some(a), Some(b)] = [left, right].map(View::written_literal)
        && let Some(value) = a.overflows(format, op, &b)
    {
        return StoredConditionTerm::constant(value);
    }
    StoredConditionTerm::machine_overflows_views(format, op, [left, right])
}

macro_rules! int32_overflows {
    ($($name:ident => $op:ident;)*) => {$(
        pub(crate) fn $name(left: KernelTerm, right: KernelTerm) -> StoredConditionTerm {
            overflows(
                MachineIntegerType::Int32,
                crate::kernel::OverflowOperation::$op,
                &left,
                &right,
            )
        }
    )*};
}

int32_overflows! {
    signed_add_overflows => Add;
    signed_subtract_overflows => Subtract;
    signed_multiply_overflows => Multiply;
    signed_divide_overflows => Divide;
    signed_shift_left_overflows => ShiftLeft;
}

/// `left relation right` at `format`, through the view constructor the old
/// constructor of that width forwards to.
pub(crate) fn compare(
    format: MachineIntegerType,
    relation: CompareRelation,
    left: &KernelTerm,
    right: &KernelTerm,
) -> StoredConditionTerm {
    let operands = [View::Shared(left), View::Shared(right)];
    match (format, relation) {
        (MachineIntegerType::Int32 | MachineIntegerType::UInt32, _) => {
            StoredConditionTerm::word32_compare_views(format, relation, operands)
        }
        (MachineIntegerType::Int64 | MachineIntegerType::UInt64, CompareRelation::Equal) => {
            StoredConditionTerm::word64_equal_views(operands)
        }
        (MachineIntegerType::UInt64, _) => {
            let [left, right] = operands;
            StoredConditionTerm::unsigned_word64_order_views(relation, left, right)
        }
        (MachineIntegerType::Int64, _) => {
            let [left, right] = operands;
            StoredConditionTerm::signed_word64_order_views(relation, left, right)
        }
        _ => StoredConditionTerm::machine_compare_views(format, relation, operands),
    }
}
