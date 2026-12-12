// Word-tag arithmetic must not inspect unrelated assumptions.
use super::*;

#[test]
fn word_tag_addition_ignores_unrelated_facts() {
    let costs = [4u64, 16, 64, 256].map(|size| {
        let _session = crate::kernel::VerificationSession::enter();
        let (bits, value) = word();
        let mut context = PureFactContext::new().assume_condition_field(
            StoredConditionTerm::uint64_equal(
                OldMachineTerm::uint64_bitwise_and(bits, OldMachineTerm::uint64_constant(1)),
                OldMachineTerm::uint64_constant(0),
            ),
            true,
        );
        for index in 0..size {
            context = context.assume_condition_field(
                StoredConditionTerm::uint64_equal(
                    OldMachineTerm::var(Variable(998_000 + index)),
                    OldMachineTerm::uint64_constant(index),
                ),
                true,
            );
        }
        let (paths, work) = crate::instrumentation::measure_deterministic_work(|| {
            apply_program_add(
                &ExecutionState::new(),
                value,
                ProgramValue::uint64_literal(1),
                None,
                None,
                Vec::new().into(),
                Vec::new(),
                &context,
            )
        });
        // Fact-stable: the carry check is recorded for the cast, not decided here.
        assert!(matches!(&paths[0].outcome,
            ExpressionOutcome::Value(ProgramValue::PointerInteger(record))
                if matches!(&record.kind,
                    PointerIntegerKind::Word { changed_bits: 1, unchecked } if unchecked.len() == 1)));
        work
    });
    assert!(
        costs[0] > 0 && costs.iter().all(|work| *work <= costs[0] + 64),
        "{costs:?}"
    );
}

#[test]
fn commuted_word_tag_or_ignores_unrelated_facts() {
    let costs = [4u64, 16, 64, 256].map(|size| {
        let _session = crate::kernel::VerificationSession::enter();
        let (_, value) = word();
        let tag = OldMachineTerm::var(Variable(997_080));
        // A plain variable tag: a second pointer carrier would be ambiguous.
        let tag_value = ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_word(tag.clone()));
        let mut context = PureFactContext::new().assume_condition_field(
            StoredConditionTerm::uint64_less_equal(tag, OldMachineTerm::uint64_constant(1)),
            true,
        );
        for index in 0..size {
            context = context.assume_condition_field(
                StoredConditionTerm::uint64_equal(
                    OldMachineTerm::var(Variable(998_000 + index)),
                    OldMachineTerm::uint64_constant(index),
                ),
                true,
            );
        }
        let (paths, work) = crate::instrumentation::measure_deterministic_work(|| {
            apply_program_bitwise_binary(
                tag_value,
                value.clone(),
                Vec::new().into(),
                Vec::new(),
                &context,
                BitwiseOperation::Or,
            )
        });
        // Fact-stable: the variable tag is recorded for the cast to bound.
        assert!(matches!(&paths[0].outcome,
            ExpressionOutcome::Value(ProgramValue::PointerInteger(record))
                if matches!(&record.kind,
                    PointerIntegerKind::Word { changed_bits: 0, unchecked } if unchecked.len() == 1)));
        work
    });
    assert!(
        costs[0] > 0 && costs.iter().all(|work| *work <= costs[0] + 64),
        "{costs:?}"
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.7s in the parallel gate"]
fn tag_clearing_equations_ignore_unrelated_and_looser_bounds() {
    let costs = [4u64, 16, 64, 256].map(|size| {
        let _session = crate::kernel::VerificationSession::enter();
        let word = OldMachineTerm::var(Variable(997_090));
        let tag = OldMachineTerm::var(Variable(997_091));
        let mut context = PureFactContext::new().assume_condition_field(
            StoredConditionTerm::uint64_less_equal(tag.clone(), OldMachineTerm::uint64_constant(1)),
            true,
        );
        for index in 0..size {
            context = context
                .assume_condition_field(
                    StoredConditionTerm::uint64_equal(
                        OldMachineTerm::var(Variable(998_000 + index)),
                        OldMachineTerm::uint64_constant(index),
                    ),
                    true,
                )
                .assume_condition_field(
                    StoredConditionTerm::uint64_less_equal(
                        tag.clone(),
                        OldMachineTerm::uint64_constant(index + 8),
                    ),
                    true,
                );
        }
        let masked = OldMachineTerm::uint64_bitwise_and(
            OldMachineTerm::uint64_bitwise_or(word.clone(), tag),
            OldMachineTerm::uint64_constant(!3),
        );
        let (equation, work) = crate::instrumentation::measure_deterministic_work(|| {
            bounded_uint64_tag_equation(&masked, &context)
        });
        let expected_left = crate::kernel::KernelTerm::retained_machine_operand(
            MachineIntegerType::UInt64,
            (&masked).into(),
        );
        let expected_right = crate::kernel::KernelTerm::retained_machine_operand(
            MachineIntegerType::UInt64,
            (&OldMachineTerm::uint64_bitwise_and(word, OldMachineTerm::uint64_constant(!3))).into(),
        );
        assert_eq!(
            equation,
            Some(
                crate::kernel::machine_integer::comparison::condition_for_operand_views(
                    MachineIntegerType::Int64,
                    crate::kernel::CompareRelation::Equal,
                    [
                        crate::kernel::MachineOperandView::Shared(&expected_left),
                        crate::kernel::MachineOperandView::Shared(&expected_right),
                    ],
                )
            )
        );
        work
    });
    assert!(
        costs[0] > 0 && costs.iter().all(|work| *work <= costs[0] + 64),
        "{costs:?}"
    );
}
