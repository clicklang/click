//! Operation bounds: the bound a quotient, right shift or remainder by a
//! positive constant puts between the result and its operand.
//!
//! For `q = x / c` with `c > 0` truncated toward zero, `x - c * q` is the
//! remainder `r`, which has the sign of `x` and `|r| <= c - 1`:
//!
//! - in an unsigned format `x >= 0`, so `c * q <= x <= c * q + (c - 1)`;
//! - in a signed one, `c * q - (c - 1) <= x <= c * q + (c - 1)`.
//!
//! A right shift `x >> k` with `k` below the width is the floor of
//! `x / 2^k` in both signednesses (the logical shift of an unsigned value,
//! the arithmetic shift of a signed one), so it has the unsigned form with
//! `c = 2^k`. For `r = x % c` the upper bound is `r <= c - 1` and, in a
//! signed format, the lower bound `-(c - 1) <= r`; an unsigned format's
//! range already says `0 <= r`.
//!
//! Every quotient here is defined: `c > 0` excludes division by zero and
//! the one signed overflow, `MIN / -1`.

use super::representation::{self, Division};
#[cfg(test)]
use crate::kernel::binary_node;
use crate::kernel::{
    IntegerTerm, OldConditionTerm, OldMachineTerm, Proposition, SharedMachineIntegerTerm,
};
use crate::kernel::{
    bits32_constant, constant_i64, constant_u32, constant_u64, int64_constant, uint64_constant,
};
use num_bigint::BigInt;
use num_traits::{One, Signed, ToPrimitive, Zero};

/// The constant a machine word spells, read as unsigned bits: a shift
/// amount is a count, whatever word carries it.
fn unsigned_constant(term: &OldMachineTerm) -> Option<BigInt> {
    match term {
        bits32_constant!(value) => Some(BigInt::from(constant_u32(*value))),
        int64_constant!(value) => Some(BigInt::from(constant_i64(*value))),
        uint64_constant!(value) => Some(BigInt::from(constant_u64(*value))),
        _ => None,
    }
}

/// A count literal keeps its own promoted type, which need not be the
/// shifted operand's type (for example a uint64 shifted by an int32 literal).
pub(crate) fn constant_shift_count(count: crate::kernel::MachineOperandView<'_>) -> Option<u32> {
    let literal = count.literal()?;
    let OldMachineTerm::Constant { format, .. } = &literal else {
        return None;
    };
    format.constant_from_term(&literal)?.to_integer().to_u32()
}

/// The positive literal divisor of a remainder at its own machine format.
pub(crate) fn positive_literal_remainder_divisor(
    ty: crate::kernel::MachineIntegerType,
    value: crate::kernel::MachineOperandView<'_>,
) -> Option<BigInt> {
    let (Division::Remainder, [_, divisor]) = representation::view_division(ty, value)? else {
        return None;
    };
    let divisor = ty.constant_from_term(&divisor.literal()?)?.to_integer();
    divisor.is_positive().then_some(divisor)
}

/// The bound a quotient, right shift or remainder by a constant takes from
/// its operand, as an Integer comparison (see the module documentation).
/// `upper` selects the upper bound. A value that is no such operation, a
/// divisor that is not a positive constant of the value's format, a shift
/// by the width or more, an unsigned remainder's lower bound, and a format
/// with no division nodes (`representation::word_division`) have none.
pub(crate) fn operation_bound(
    value: &SharedMachineIntegerTerm,
    upper: bool,
) -> Option<Proposition> {
    let ty = value.ty();
    let format = ty.format();
    let signed = format.is_signed();
    let (division, [operand, divisor]) = representation::view_division(ty, value.operand_view())?;
    let divisor_word = divisor.literal()?;
    let divisor = &divisor_word;
    let divisor = match division {
        Division::ShiftRight => {
            let amount = usize::try_from(unsigned_constant(divisor)?).ok()?;
            if amount >= usize::try_from(format.bits()).ok()? {
                return None;
            }
            BigInt::one() << amount
        }
        // A signed divisor is read at its format: the word `0xffffffff`
        // is `-1`, not a positive number.
        Division::Quotient | Division::Remainder if signed => {
            ty.constant_from_term(divisor)?.to_integer()
        }
        Division::Quotient | Division::Remainder => unsigned_constant(divisor)?,
    };
    if divisor <= BigInt::zero() {
        return None;
    }
    let slack = &divisor - BigInt::one();
    let observed = IntegerTerm::Machine(value.clone());
    let condition = match division {
        Division::Quotient | Division::ShiftRight => {
            let operand = operand.observe(ty)?;
            let scaled =
                IntegerTerm::Multiply(IntegerTerm::constant(divisor).into(), observed.into());
            match (upper, signed && division == Division::Quotient) {
                (true, _) => crate::kernel::IntegerComparisonOperator::LessEqual.condition(
                    operand,
                    IntegerTerm::Add(scaled.into(), IntegerTerm::constant(slack).into()),
                ),
                (false, false) => {
                    crate::kernel::IntegerComparisonOperator::LessEqual.condition(scaled, operand)
                }
                (false, true) => crate::kernel::IntegerComparisonOperator::LessEqual.condition(
                    IntegerTerm::Add(scaled.into(), IntegerTerm::constant(-slack).into()),
                    operand,
                ),
            }
        }
        Division::Remainder if upper => crate::kernel::IntegerComparisonOperator::LessEqual
            .condition(observed, IntegerTerm::constant(slack)),
        Division::Remainder if signed => crate::kernel::IntegerComparisonOperator::LessEqual
            .condition(IntegerTerm::constant(-slack), observed),
        Division::Remainder => return None,
    };
    Some(Proposition::condition_is(condition, true))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::MachineBinaryOp;
    use crate::kernel::{MachineIntegerType, Variable};

    fn machine(ty: MachineIntegerType, value: OldMachineTerm) -> SharedMachineIntegerTerm {
        SharedMachineIntegerTerm::intern(ty, value)
    }

    fn less_equal(left: IntegerTerm, right: IntegerTerm) -> Proposition {
        Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::LessEqual.condition(left, right),
            true,
        )
    }

    fn scaled(divisor: i64, value: &SharedMachineIntegerTerm) -> IntegerTerm {
        IntegerTerm::Multiply(
            IntegerTerm::constant_i64(divisor).into(),
            IntegerTerm::Machine(value.clone()).into(),
        )
    }

    fn plus(term: IntegerTerm, constant: i64) -> IntegerTerm {
        IntegerTerm::Add(term.into(), IntegerTerm::constant_i64(constant).into())
    }

    #[test]
    fn a_signed_quotient_is_within_its_divisor_of_its_operand_either_way() {
        for (ty, word, divisor) in [
            (
                MachineIntegerType::Int32,
                OldMachineTerm::Variable(Variable(173_001)),
                OldMachineTerm::constant(8),
            ),
            (
                MachineIntegerType::Int64,
                OldMachineTerm::Variable(Variable(173_001)),
                OldMachineTerm::int64_constant(8),
            ),
        ] {
            let operand = IntegerTerm::from_machine(ty, word.clone()).unwrap();
            let quotient = machine(
                ty,
                representation_quotient(ty, word.clone(), divisor.clone()),
            );
            // `8 * q - 7 <= x` and `x <= 8 * q + 7`: truncation toward zero
            // leaves a remainder with the sign of `x`.
            assert_eq!(
                operation_bound(&quotient, false),
                Some(less_equal(plus(scaled(8, &quotient), -7), operand.clone()))
            );
            assert_eq!(
                operation_bound(&quotient, true),
                Some(less_equal(operand.clone(), plus(scaled(8, &quotient), 7)))
            );
            // A remainder lies in `-7..=7`.
            let remainder = machine(
                ty,
                match ty {
                    MachineIntegerType::Int32 => binary_node!(
                        Int32,
                        Remainder,
                        Box::new(word.clone()),
                        Box::new(divisor.clone()),
                    ),
                    _ => OldMachineTerm::Binary {
                        format: MachineIntegerType::Int64,
                        op: MachineBinaryOp::Remainder,
                        left: Box::new(word.clone()),
                        right: Box::new(divisor.clone()),
                    },
                },
            );
            let observed = IntegerTerm::Machine(remainder.clone());
            assert_eq!(
                operation_bound(&remainder, false),
                Some(less_equal(IntegerTerm::constant_i64(-7), observed.clone()))
            );
            assert_eq!(
                operation_bound(&remainder, true),
                Some(less_equal(observed, IntegerTerm::constant_i64(7)))
            );
            // An arithmetic shift is the floor: `8 * (x >> 3) <= x`.
            let shifted = machine(
                ty,
                match ty {
                    MachineIntegerType::Int32 => binary_node!(
                        Int32,
                        ShiftRight,
                        Box::new(word.clone()),
                        Box::new(OldMachineTerm::constant(3)),
                    ),
                    _ => OldMachineTerm::Binary {
                        format: MachineIntegerType::Int64,
                        op: MachineBinaryOp::ShiftRight,
                        left: Box::new(word.clone()),
                        right: Box::new(OldMachineTerm::constant(3)),
                    },
                },
            );
            assert_eq!(
                operation_bound(&shifted, false),
                Some(less_equal(scaled(8, &shifted), operand.clone()))
            );
            assert_eq!(
                operation_bound(&shifted, true),
                Some(less_equal(operand, plus(scaled(8, &shifted), 7)))
            );
        }
    }

    fn representation_quotient(
        ty: MachineIntegerType,
        word: OldMachineTerm,
        divisor: OldMachineTerm,
    ) -> OldMachineTerm {
        match ty {
            MachineIntegerType::Int32 => {
                binary_node!(Int32, Divide, Box::new(word), Box::new(divisor))
            }
            _ => OldMachineTerm::Binary {
                format: MachineIntegerType::Int64,
                op: MachineBinaryOp::Divide,
                left: Box::new(word),
                right: Box::new(divisor),
            },
        }
    }

    #[test]
    fn a_signed_divisor_is_read_at_its_format() {
        // The word `0xfffffff8` is `-8` in `int32`, which bounds nothing,
        // though its unsigned reading is a large positive number.
        let x = Box::new(OldMachineTerm::Variable(Variable(173_002)));
        for divisor in [
            OldMachineTerm::constant(-8i32 as u32),
            OldMachineTerm::constant(0),
        ] {
            for word in [
                binary_node!(Int32, Divide, x.clone(), Box::new(divisor.clone())),
                binary_node!(Int32, Remainder, x.clone(), Box::new(divisor.clone())),
            ] {
                let value = machine(MachineIntegerType::Int32, word);
                assert_eq!(operation_bound(&value, false), None);
                assert_eq!(operation_bound(&value, true), None);
            }
        }
        // A shift by the width or more, or by a negative count, has none.
        for amount in [32u32, -1i32 as u32] {
            let value = machine(
                MachineIntegerType::Int32,
                binary_node!(
                    Int32,
                    ShiftRight,
                    x.clone(),
                    Box::new(OldMachineTerm::constant(amount)),
                ),
            );
            assert_eq!(operation_bound(&value, true), None);
        }
    }
}
