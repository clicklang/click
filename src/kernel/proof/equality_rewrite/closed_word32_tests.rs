use super::*;
use crate::kernel::test_terms::{machine_literal, machine_variable};

mod scaling_tests {
    include!("../../../scaling_tests/kernel/proof/equality_rewrite/closed_word32_tests.rs");
}

fn rewrite_observation(
    format: MachineIntegerType,
    expression: KernelTerm,
    variable: &KernelTerm,
    replacement: KernelTerm,
) -> Proposition {
    let machine = SharedMachineIntegerTerm::from_shared(format, expression).unwrap();
    let goal = Proposition::condition_is(
        crate::kernel::IntegerComparisonOperator::LessEqual.written(
            IntegerTerm::Machine(machine).into(),
            IntegerTerm::constant_i64(5).into(),
        ),
        true,
    );
    let equality = Proposition::condition_is(
        crate::kernel::StoredConditionTerm::machine_compare(
            format,
            CompareRelation::Equal,
            [
                crate::kernel::MachineOperandView::Shared(variable),
                crate::kernel::MachineOperandView::Shared(&replacement),
            ],
        ),
        true,
    );
    PureFactStore::from_ordered(std::slice::from_ref(&equality))
        .check_equality_rewrite(&goal, &equality)
        .unwrap()
        .proposition()
        .clone()
}

#[test]
fn newly_closed_word32_arithmetic_uses_the_signedness_of_the_operator() {
    let _session = VerificationSession::enter();
    use MachineIntegerType as T;
    for (format, value, operand, expected) in [
        (T::Int32, 9i64, 3i64, [3i64, 0, 1]),
        (T::Int32, -10, 3, [-3, -1, -2]),
        (
            T::UInt32,
            i64::from(u32::MAX),
            3,
            [1_431_655_765, 0, 536_870_911],
        ),
        (
            T::UInt32,
            i64::from(u32::MAX),
            1,
            [i64::from(u32::MAX), 0, i64::from(i32::MAX)],
        ),
    ] {
        let variable = machine_variable(format, Variable(992590));
        let word = |n: i64| machine_literal(format, u128::from(n as u32));
        for (operator, expected) in [
            MachineBinaryOp::Divide,
            MachineBinaryOp::Remainder,
            MachineBinaryOp::ShiftRight,
        ]
        .into_iter()
        .zip(expected)
        {
            let expression = KernelTerm::machine_binary_shared(
                format,
                operator,
                [variable.clone(), word(operand)],
            );
            let exports = KernelTermExport::machine_export_count();
            assert_eq!(
                rewrite_observation(format, expression, &variable, word(value)),
                Proposition::condition_is(
                    crate::kernel::IntegerComparisonOperator::LessEqual.written(
                        IntegerTerm::constant_i64(expected).into(),
                        IntegerTerm::constant_i64(5).into()
                    ),
                    true
                ),
                "{format:?} {operator:?}, value={value}",
            );
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }
}

#[test]
fn newly_closed_word32_arithmetic_keeps_undefined_values_opaque() {
    let _session = VerificationSession::enter();
    use MachineBinaryOp as O;
    use MachineIntegerType as T;
    for (format, operator, value, operand) in [
        (T::Int32, O::Divide, 9i64, 0i64),
        (T::UInt32, O::Remainder, 9, 0),
        (T::Int32, O::Divide, i64::from(i32::MIN), -1),
        (T::Int32, O::Remainder, i64::from(i32::MIN), -1),
        (T::Int32, O::ShiftRight, 9, -1),
        (T::Int32, O::ShiftRight, 9, 32),
        (T::UInt32, O::ShiftRight, 9, 32),
    ] {
        let variable = machine_variable(format, Variable(992591));
        let word = |n: i64| machine_literal(format, u128::from(n as u32));
        let expression =
            KernelTerm::machine_binary_shared(format, operator, [variable.clone(), word(operand)]);
        let result = rewrite_observation(format, expression, &variable, word(value));
        let Some((crate::kernel::IntegerComparisonOperator::LessEqual, [left, _], true)) =
            &result.written_integer_comparison()
        else {
            panic!("{result:?}");
        };
        assert!(
            matches!(left.as_ref(), IntegerTerm::Machine(_)),
            "{format:?} {operator:?}: {result:?}"
        );
    }
}

#[test]
fn selected_literal_comparison_operands_keep_their_native_encoding() {
    use crate::kernel::proof::term_rewrite::TermRewrite;
    use MachineIntegerType as T;
    for format in [T::Int32, T::UInt32, T::Int64, T::UInt64] {
        for relation in [
            CompareRelation::Equal,
            CompareRelation::LessThan,
            CompareRelation::LessEqual,
            CompareRelation::GreaterThan,
            CompareRelation::GreaterEqual,
        ] {
            for bits in [0, 3, u32::MAX] {
                let _session = VerificationSession::enter();
                let literal = machine_literal(format, bits.into());
                let flag = StoredConditionTerm::variable(Variable(992597));
                let choice = KernelTerm::machine_if_shared(
                    format,
                    [
                        flag.kernel_operand(),
                        machine_variable(format, Variable(992598)),
                        literal.clone(),
                    ],
                );
                for reverse in [false, true] {
                    let [left, right] = if reverse {
                        [literal.clone(), choice.clone()]
                    } else {
                        [choice.clone(), literal.clone()]
                    };
                    let input = crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                        format,
                        relation,
                        [
                            crate::kernel::MachineOperandView::Shared(&left),
                            crate::kernel::MachineOperandView::Shared(&right),
                        ],
                    );
                    let exports = KernelTermExport::machine_export_count();
                    let result = TermRewrite::for_condition_operands(
                        flag.producer_view(),
                        crate::kernel::StoredConditionTerm::constant(false).producer_view(),
                    )
                    .rewrite_written_field(&input);
                    let expected = if format.format().bits() == 32 {
                        T::Int32
                    } else {
                        format
                    };
                    let actual = result
                        .producer_view()
                        .comparison()
                        .map(|(ty, op, operands)| {
                            (
                                ty,
                                op,
                                operands.map(|operand| operand.written_literal_bits()),
                            )
                        });
                    assert_eq!(KernelTermExport::machine_export_count(), exports);
                    assert_eq!(
                        actual,
                        Some((format, relation, [Some((expected, u128::from(bits))); 2])),
                        "{format:?}, {relation:?}, bits={bits}, reverse={reverse}"
                    );
                }
            }
        }
    }
}

fn selected_word32_literal_goal(format: MachineIntegerType, literal: u32) -> Proposition {
    let variable = machine_variable(format, Variable(992599));
    let equality = StoredConditionTerm::machine_compare(
        format,
        CompareRelation::Equal,
        [&variable, &machine_literal(format, 10)].map(MachineOperandView::Shared),
    );
    let choice = KernelTerm::machine_if_shared(
        format,
        [
            equality.kernel_operand(),
            variable,
            machine_literal(format, literal.into()),
        ],
    );
    Proposition::condition_is(
        StoredConditionTerm::from_written_machine_comparison(
            format,
            CompareRelation::LessEqual,
            [&choice, &KernelTerm::int32_literal(100)].map(MachineOperandView::Shared),
        ),
        true,
    )
}

fn selected_word32_literal_equality(format: MachineIntegerType) -> Proposition {
    Proposition::condition_is(
        StoredConditionTerm::machine_compare(
            format,
            CompareRelation::Equal,
            [
                &machine_variable(format, Variable(992599)),
                &KernelTerm::int32_literal(9),
            ]
            .map(MachineOperandView::Shared),
        ),
        true,
    )
}
