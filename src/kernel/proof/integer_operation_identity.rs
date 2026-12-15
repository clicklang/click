//! A machine addition, subtraction or multiplication whose mathematical
//! result lies inside its format's range is that mathematical result
//! (`kernel::machine_integer::identity`). The certificate names exactly two
//! bounds on the mathematical result.

use super::arithmetic_special::ArithmeticRuleError as Error;
use super::integer_interval_bounds::order;
#[cfg(test)]
use crate::kernel::binary_node;
use crate::kernel::machine_integer::{identity::mathematical, range};
use crate::kernel::{IntegerComparisonOperator, Proposition};

pub(super) fn check(
    node: usize,
    bounds: &[usize],
    premises: &[Proposition],
    result: &Proposition,
) -> Result<(), Error> {
    let invalid = || Error::InvalidIntegerOperationIdentity(node);
    if crate::instrumentation::deadline_exceeded_with_work(5) {
        return Err(Error::WorkLimitExceeded);
    }
    if bounds.len() != 2 {
        return Err(invalid());
    }
    let Some((IntegerComparisonOperator::Equal, [a, b], true)) =
        &result.written_integer_comparison()
    else {
        return Err(invalid());
    };
    let (ty, value, stated) = if let Some((ty, value)) = mathematical(a) {
        (ty, value, b)
    } else if let Some((ty, value)) = mathematical(b) {
        (ty, value, a)
    } else {
        return Err(invalid());
    };
    if !crate::kernel::machine_integer::identity::same_exact_value(&value, stated) {
        return Err(invalid());
    }
    let lower = premises
        .get(bounds[0])
        .ok_or(Error::InvalidPremise(bounds[0]))?;
    let upper = premises
        .get(bounds[1])
        .ok_or(Error::InvalidPremise(bounds[1]))?;
    let [lo, operand] = &order(lower).ok_or_else(invalid)?;
    let [other_operand, hi] = &order(upper).ok_or_else(invalid)?;
    if operand != stated || other_operand != stated {
        return Err(invalid());
    }
    let (lo, hi) = lo.as_const().zip(hi.as_const()).ok_or_else(invalid)?;
    // Endpoints supplied by the certificate may have arbitrary bit length.
    let work = usize::try_from(lo.bits())
        .unwrap_or(usize::MAX)
        .saturating_add(usize::try_from(hi.bits()).unwrap_or(usize::MAX))
        .saturating_add(512);
    if crate::instrumentation::deadline_exceeded_with_work(work) {
        return Err(Error::WorkLimitExceeded);
    }
    let (min, max) = range::range(ty);
    if lo > hi || lo < &min || hi > &max {
        return Err(invalid());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    fn check_rule(
        bounds: Vec<usize>,
        goal: &crate::kernel::Proposition,
        premises: &[crate::kernel::Proposition],
    ) -> Result<(), super::Error> {
        super::check(0, &bounds, premises, goal)
    }

    use super::*;
    use crate::kernel::machine_integer::{Operation, representation};

    use crate::kernel::{IntegerTerm, MachineIntegerType, OldMachineTerm, Variable};
    use MachineIntegerType as Ty;
    use num_bigint::BigInt;

    fn le(a: IntegerTerm, b: IntegerTerm) -> Proposition {
        Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::LessEqual.condition(a, b),
            true,
        )
    }
    fn equal(a: IntegerTerm, b: IntegerTerm) -> Proposition {
        Proposition::condition_is(
            crate::kernel::IntegerComparisonOperator::Equal.condition(a, b),
            true,
        )
    }

    fn operation(
        ty: Ty,
        subtract: bool,
        left: OldMachineTerm,
        right: OldMachineTerm,
    ) -> OldMachineTerm {
        let operation = if subtract {
            Operation::Subtract
        } else {
            Operation::Add
        };
        representation::operation_word(ty, operation, Box::new(left), Box::new(right))
            .expect("the format has ring operations")
    }
    /// Premises bounding the mathematical result by `[lo, hi]`, and the
    /// identity `to_integer(a op b) == to_integer(a) op to_integer(b)`.
    fn inputs(
        ty: Ty,
        subtract: bool,
        lo: BigInt,
        hi: BigInt,
    ) -> (Vec<Proposition>, Proposition, IntegerTerm) {
        let left = OldMachineTerm::var(Variable(171_001));
        let right = OldMachineTerm::var(Variable(171_002));
        let observe = |value: &OldMachineTerm| {
            IntegerTerm::from_machine(ty, crate::kernel::MachineOperandView::Old(&value.clone()))
                .unwrap()
        };
        let value = if subtract {
            IntegerTerm::subtract(observe(&left), observe(&right))
        } else {
            IntegerTerm::add(observe(&left), observe(&right))
        };
        let observed = IntegerTerm::from_machine(
            ty,
            crate::kernel::MachineOperandView::Old(&operation(
                ty,
                subtract,
                left.clone(),
                right.clone(),
            )),
        )
        .unwrap();
        (
            vec![
                le(IntegerTerm::constant(lo), value.clone()),
                le(value.clone(), IntegerTerm::constant(hi)),
            ],
            equal(observed, value.clone()),
            value,
        )
    }

    #[test]
    fn integer_operation_identity_accepts_in_range_results_in_either_orientation() {
        for ty in [
            Ty::Int8,
            Ty::UInt8,
            Ty::Int16,
            Ty::UInt16,
            Ty::Int32,
            Ty::UInt32,
            Ty::Int64,
            Ty::UInt64,
        ] {
            let (min, max) = ty.format().bounds();
            for subtract in [false, true] {
                let (premises, goal, _) = inputs(ty, subtract, min.clone(), max.clone());
                assert!(check_rule(vec![0, 1], &goal, &premises).is_ok());
                let Some((IntegerComparisonOperator::Equal, [a, b], true)) =
                    &goal.written_integer_comparison()
                else {
                    unreachable!()
                };
                let flipped = equal(b.as_ref().clone(), a.as_ref().clone());
                assert!(check_rule(vec![0, 1], &flipped, &premises).is_ok());
                let (narrow, goal, _) = inputs(ty, subtract, 0.into(), 7.into());
                assert!(check_rule(vec![0, 1], &goal, &narrow).is_ok());
            }
        }
    }

    #[test]
    fn integer_operation_identity_refuses_missing_wrong_and_out_of_range_bounds() {
        for ty in [Ty::Int32, Ty::UInt32, Ty::Int64, Ty::UInt64] {
            let (min, max) = ty.format().bounds();
            let (premises, goal, value) = inputs(ty, true, min.clone(), max.clone());
            for bounds in [
                vec![],
                vec![0],
                vec![1, 0],
                vec![0, 0],
                vec![0, 1, 1],
                vec![0, 2],
            ] {
                assert!(check_rule(bounds, &goal, &premises).is_err());
            }
            for altered in [
                vec![
                    le(IntegerTerm::constant(min.clone() - 1), value.clone()),
                    premises[1].clone(),
                ],
                vec![
                    premises[0].clone(),
                    le(value.clone(), IntegerTerm::constant(max.clone() + 1)),
                ],
                vec![
                    le(IntegerTerm::constant(5.into()), value.clone()),
                    le(value.clone(), IntegerTerm::constant(4.into())),
                ],
                vec![
                    le(
                        IntegerTerm::constant(min.clone()),
                        IntegerTerm::var(Variable(171_003)),
                    ),
                    premises[1].clone(),
                ],
                vec![
                    Proposition::condition_is(
                        crate::kernel::IntegerComparisonOperator::LessEqual
                            .condition(IntegerTerm::constant(min.clone()), value.clone()),
                        false,
                    ),
                    premises[1].clone(),
                ],
            ] {
                assert!(check_rule(vec![0, 1], &goal, &altered).is_err());
            }
        }
    }

    #[test]
    fn integer_operation_identity_refuses_mismatched_operations_types_and_polarity() {
        let left = OldMachineTerm::var(Variable(171_001));
        let right = OldMachineTerm::var(Variable(171_002));
        let (premises, goal, value) = inputs(
            Ty::Int32,
            false,
            Ty::Int32.format().bounds().0,
            Ty::Int32.format().bounds().1,
        );
        // The stated value must be the operation's own: a sum is not a difference.
        let difference = IntegerTerm::subtract(
            IntegerTerm::from_machine(
                Ty::Int32,
                crate::kernel::MachineOperandView::Old(&left.clone()),
            )
            .unwrap(),
            IntegerTerm::from_machine(
                Ty::Int32,
                crate::kernel::MachineOperandView::Old(&right.clone()),
            )
            .unwrap(),
        );
        let observed = IntegerTerm::from_machine(
            Ty::Int32,
            crate::kernel::MachineOperandView::Old(&operation(
                Ty::Int32,
                false,
                left.clone(),
                right.clone(),
            )),
        )
        .unwrap();
        let wrong = equal(observed.clone(), difference);
        assert!(check_rule(vec![0, 1], &wrong, &premises).is_err());
        // An operation in another type does not match the stated width.
        for (ty, other) in [
            (Ty::Int64, Ty::Int32),
            (Ty::UInt32, Ty::Int64),
            (Ty::UInt64, Ty::Int64),
        ] {
            let Some(observed) = IntegerTerm::from_machine(
                ty,
                crate::kernel::MachineOperandView::Old(&operation(
                    other,
                    false,
                    left.clone(),
                    right.clone(),
                )),
            ) else {
                continue;
            };
            let forged = equal(observed, value.clone());
            assert!(check_rule(vec![0, 1], &forged, &premises).is_err());
        }
        // Unsigned bounds do not license a signed identity's wider range.
        let (unsigned, _, _) = inputs(Ty::UInt32, false, 0.into(), Ty::UInt32.format().bounds().1);
        assert!(check_rule(vec![0, 1], &goal, &unsigned).is_err());
        // A multiplication is not an addition.
        let product = IntegerTerm::from_machine(
            Ty::Int32,
            crate::kernel::MachineOperandView::Old(&binary_node!(Int32, Multiply, left, right)),
        )
        .unwrap();
        let forged = equal(product, value);
        assert!(check_rule(vec![0, 1], &forged, &premises).is_err());
        let Proposition::ConditionIs(condition, true) = goal.clone() else {
            unreachable!()
        };
        let negated = Proposition::condition_is(condition, false);
        assert!(check_rule(vec![0, 1], &negated, &premises).is_err());
    }
}
