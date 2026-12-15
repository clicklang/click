//! Range: `min(F) <= to_integer(v) <= max(F)` for every value `v` of a
//! format `F`. A term of format `F` denotes an element of `F`'s range
//! (`docs/internals/kernel.md`, "One meaning for a narrow value"), so this
//! holds of every observation with no premise.

use crate::kernel::{
    IntegerTerm, MachineIntegerType, Proposition, SharedIntegerTerm, SharedMachineIntegerTerm,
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
                let (minimum, maximum) = format.format().bounds();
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
pub(crate) fn range(ty: MachineIntegerType) -> (BigInt, BigInt) {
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
pub(crate) fn observation_range(value: &SharedMachineIntegerTerm) -> (BigInt, BigInt) {
    match value.value_reading() {
        Some(IntegerTerm::Machine(read)) => range(read.ty()),
        _ => range(value.ty()),
    }
}

/// The word that spells the constant `value` at `ty`, or `None` when
/// `value` is outside `ty`'s range.
#[cfg(test)]
pub(crate) fn constant_word(
    ty: MachineIntegerType,
    value: &BigInt,
) -> Option<crate::kernel::OldMachineTerm> {
    ty.constant_term(crate::kernel::MachineIntegerConstant::from_integer(
        ty.format(),
        value,
    )?)
}
