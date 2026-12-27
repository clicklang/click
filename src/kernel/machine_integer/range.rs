//! Range: `min(F) <= to_integer(v) <= max(F)` for every value `v` of a
//! format `F`. A term of format `F` denotes an element of `F`'s range
//! (`docs/internals/kernel.md`, "One meaning for a narrow value"), so this
//! holds of every observation with no premise.

use super::comparison::written_integer_comparison;
use crate::kernel::{
    BooleanOperandView, IntegerComparisonOperator, IntegerTerm, MachineIntegerType, Proposition,
    SharedIntegerTerm, SharedMachineIntegerTerm,
};
use num_bigint::BigInt;
use std::sync::OnceLock;

/// One format's inclusive range, as numbers and as the interned `Integer`
/// constants a bound fact names.
pub(crate) struct FormatRange {
    pub(crate) minimum: BigInt,
    pub(crate) maximum: BigInt,
    pub(crate) minimum_term: SharedIntegerTerm,
    pub(crate) maximum_term: SharedIntegerTerm,
}

/// The range of `ty`, read from a table built once for the ten formats.
/// A range depends on its format alone, so no caller rebuilds the bounds or
/// their constants. Building the table charges nothing: it is the same
/// whichever verification first needs it.
pub(crate) fn format_range(ty: MachineIntegerType) -> &'static FormatRange {
    static TABLE: OnceLock<[FormatRange; 10]> = OnceLock::new();
    let table = TABLE.get_or_init(|| {
        crate::instrumentation::without_charging(|| {
            super::FORMATS.map(|format| {
                let (minimum, maximum) = format.bounds();
                FormatRange {
                    minimum_term: IntegerTerm::constant(minimum.clone()).into(),
                    maximum_term: IntegerTerm::constant(maximum.clone()).into(),
                    minimum,
                    maximum,
                }
            })
        })
    });
    let index = super::FORMATS
        .iter()
        .position(|format| *format == ty)
        .expect("every machine integer type is a format");
    &table[index]
}

/// The inclusive range of `ty`: one table read.
pub fn range(ty: MachineIntegerType) -> (BigInt, BigInt) {
    crate::instrumentation::record_deterministic_work(1);
    let range = format_range(ty);
    (range.minimum.clone(), range.maximum.clone())
}

/// The bound the range of `value`'s format puts on its observation:
/// `MIN <= to_integer(value)`, or with `upper`, `to_integer(value) <= MAX`.
/// The format is that of the observation's value reading (rule W): a
/// widening's value lies in its operand's range, so
/// `to_integer(x as uint32) <= 65535` for a `uint16` `x`. The observation
/// is stated as written.
pub(crate) fn range_fact(value: &SharedMachineIntegerTerm, upper: bool) -> Proposition {
    let (min, max) = observation_range(value);
    let observed = IntegerTerm::Machine(value.clone());
    let condition = if upper {
        crate::kernel::IntegerComparisonOperator::LessEqual
            .condition(observed, IntegerTerm::constant(max))
    } else {
        crate::kernel::IntegerComparisonOperator::LessEqual
            .condition(IntegerTerm::constant(min), observed)
    };
    Proposition::condition_is(condition, true)
}

/// The range of an observation's value: its format's, or the format of its
/// value reading (rule W) when it has one, which a conversion's value never
/// leaves. One cached lookup.
pub fn observation_range(value: &SharedMachineIntegerTerm) -> (BigInt, BigInt) {
    match value.value_reading() {
        Some(IntegerTerm::Machine(read)) => range(read.ty()),
        _ => range(value.ty()),
    }
}

/// How many operators [`order_holds_at_every_value`] reads.
const ORDER_OPERATORS: usize = 32;

/// Whether an `Integer` comparison holds whatever values its machine operands
/// take: each observation ranges over its format, and `+ - *` combine the
/// ranges. `(to_integer(i) - to_integer(j) + 1) * 8 <= 18446744073709551616`
/// holds of every `int32` `i` and `j`, and not of every `uint64`. It reads the
/// comparison alone, no facts, and answers `false` past [`ORDER_OPERATORS`].
pub fn order_holds_at_every_value(condition: BooleanOperandView<'_>) -> bool {
    use IntegerComparisonOperator as Op;
    let Some((operator, [left, right])) = written_integer_comparison(condition) else {
        return false;
    };
    let mut operators = ORDER_OPERATORS;
    let (Some((left_min, left_max)), Some((right_min, right_max))) = (
        value_range(&left, &mut operators),
        value_range(&right, &mut operators),
    ) else {
        return false;
    };
    match operator {
        Op::LessThan => left_max < right_min,
        Op::LessEqual => left_max <= right_min,
        Op::GreaterThan => left_min > right_max,
        Op::GreaterEqual => left_min >= right_max,
        Op::Equal | Op::NotEqual => false,
    }
}

fn value_range(term: &IntegerTerm, operators: &mut usize) -> Option<(BigInt, BigInt)> {
    *operators = operators.checked_sub(1)?;
    crate::instrumentation::record_deterministic_work(1);
    Some(match term {
        IntegerTerm::Constant(value) => (value.clone(), value.clone()),
        IntegerTerm::Machine(value) => observation_range(value),
        IntegerTerm::Add(left, right) => {
            let (a, b) = value_range(left, operators)?;
            let (c, d) = value_range(right, operators)?;
            (a + c, b + d)
        }
        IntegerTerm::Subtract(left, right) => {
            let (a, b) = value_range(left, operators)?;
            let (c, d) = value_range(right, operators)?;
            (a - d, b - c)
        }
        IntegerTerm::Multiply(left, right) => {
            let (a, b) = value_range(left, operators)?;
            let (c, d) = value_range(right, operators)?;
            let products = [&a * &c, &a * &d, &b * &c, &b * &d];
            (
                products.iter().min()?.clone(),
                products.iter().max()?.clone(),
            )
        }
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::{KernelTerm, StoredConditionTerm, Variable, test_terms};

    fn spans(format: MachineIntegerType, width: i64) -> StoredConditionTerm {
        let observe = |id| {
            let root: KernelTerm = test_terms::machine_variable(format, Variable(id));
            IntegerTerm::Machine(SharedMachineIntegerTerm::from_shared(format, root).unwrap())
        };
        let distance = IntegerTerm::subtract(observe(991_001), observe(991_002));
        IntegerComparisonOperator::LessEqual.condition(
            IntegerTerm::multiply(
                IntegerTerm::add(distance, IntegerTerm::constant_i64(1)),
                IntegerTerm::constant_i64(width),
            ),
            IntegerTerm::constant(BigInt::from(1u128 << 64)),
        )
    }

    #[test]
    fn an_order_holds_at_every_value_only_when_the_formats_bound_it() {
        let _session = crate::kernel::VerificationSession::enter();
        use MachineIntegerType::{Int32, Int64, UInt64};
        for (format, width, holds) in [
            (Int32, i64::from(u32::MAX), true),
            (Int32, 1 << 33, false),
            (UInt64, 1, true),
            (Int64, 1, true),
            (UInt64, 2, false),
            (Int64, 2, false),
        ] {
            assert_eq!(
                order_holds_at_every_value(spans(format, width).operand_view()),
                holds,
                "{format:?} {width}"
            );
        }
    }
}
