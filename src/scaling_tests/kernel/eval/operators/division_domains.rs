use super::*;
use crate::kernel::test_terms as t;

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.7s in the parallel gate"]
fn division_domain_checks_do_not_scan_unrelated_assumptions() {
    for established in [false, true] {
        let mut costs = Vec::new();
        for size in [0, 128, 512] {
            let _session = crate::kernel::VerificationSession::enter();
            let left = int32_variable(970_001 + size * 4);
            let right = int32_variable(970_002 + size * 4);
            let mut facts = PureFactContext::new();
            for index in 0..size {
                facts = facts.assume_condition_field(
                    crate::kernel::test_terms::root_condition::int32_equal(
                        crate::kernel::test_terms::int32_var(Variable(971_000 + index)),
                        crate::kernel::test_terms::int32_literal(index as u32),
                    ),
                    true,
                );
            }
            if established {
                let [l, r] = views(&left, &right);
                facts = facts.assume_proposition(Proposition::signed_division_exclusion_views(
                    MachineIntegerType::Int32,
                    l,
                    r,
                ));
            }
            let (paths, work) = crate::instrumentation::measure_deterministic_work(|| {
                apply_nonzero(left, right, ExecutionFacts::new(), vec![], &facts, result)
            });
            assert_eq!(paths.len(), if established { 1 } else { 2 });
            costs.push(work);
        }
        assert!(
            costs.iter().all(|cost| *cost == costs[0]),
            "established={established}: {costs:?}"
        );
    }
}

#[test]
fn literal_or_zero_check_ignores_related_and_unrelated_bounds() {
    let format = MachineIntegerType::Int32;
    let word = t::int32_var(Variable(972_001));
    let divisor = t::machine_binary(
        format,
        MachineBinaryOp::BitwiseOr,
        word.clone(),
        t::int32_literal(1),
    );
    let zero = t::root_condition::int32_equal(divisor.clone(), t::int32_literal(0));
    for related in [false, true] {
        let samples = [4u32, 16, 64, 256].map(|size| {
            let facts = (0..size).fold(PureFactContext::new(), |facts, index| {
                let value = if related {
                    word.clone()
                } else {
                    t::int32_var(Variable(972_100 + u64::from(index)))
                };
                facts.assume_condition_field(
                    t::root_condition::signed_greater_equal(value, t::int32_literal(!index)),
                    true,
                )
            });
            let (decision, work) = crate::instrumentation::measure_deterministic_work(|| {
                decide_zero(
                    MachineOperandView::Shared(&divisor),
                    &zero,
                    &facts,
                    &ExecutionFacts::new(),
                )
            });
            assert_eq!(decision, Some(false));
            work
        });
        assert_eq!(samples, [samples[0]; 4], "{related}: {samples:?}");
    }
}

#[test]
fn computed_divisor_queries_use_indexed_operand_facts() {
    let format = MachineIntegerType::Int32;
    let word = t::int32_var(Variable(973_001));
    let literal = t::int32_literal(1);
    let positive = t::int32_var(Variable(973_002));
    let xor = t::machine_binary(
        format,
        MachineBinaryOp::BitwiseXor,
        word.clone(),
        literal.clone(),
    );
    let or = t::machine_binary(
        format,
        MachineBinaryOp::BitwiseOr,
        word.clone(),
        positive.clone(),
    );
    let zero = t::root_condition::int32_equal(xor.clone(), t::int32_literal(0));
    let or_zero = t::root_condition::int32_equal(or.clone(), t::int32_literal(0));
    let path = ExecutionFacts::new();
    for related in [false, true] {
        let samples = [4, 16, 64].map(|size| {
            let mut facts = PureFactContext::new()
                .assume_condition_field(
                    t::root_condition::int32_equal(word.clone(), literal.clone()),
                    false,
                )
                .assume_condition_field(
                    t::root_condition::signed_greater_than(positive.clone(), t::int32_literal(0)),
                    true,
                )
                .assume_condition_field(
                    t::root_condition::signed_greater_equal(word.clone(), t::int32_literal(0)),
                    true,
                );
            for index in 0..size {
                let value = if related {
                    word.clone()
                } else {
                    t::int32_var(Variable(973_100 + u64::from(index)))
                };
                facts = facts.assume_condition_field(
                    t::root_condition::signed_less_equal(value, t::int32_literal(100 + index)),
                    true,
                );
            }
            let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
                (
                    decide_zero(MachineOperandView::Shared(&xor), &zero, &facts, &path),
                    decide_zero(MachineOperandView::Shared(&or), &or_zero, &facts, &path),
                    bitwise_excludes(format, MachineOperandView::Shared(&or), true, &facts, &path),
                    bitwise_excludes(
                        format,
                        MachineOperandView::Shared(&xor),
                        true,
                        &facts,
                        &path,
                    ),
                )
            });
            assert_eq!(result, (Some(false), Some(false), true, true));
            work
        });
        let minimum = samples.iter().copied().min().unwrap();
        assert!(
            samples.iter().all(|&work| work <= minimum + 6),
            "{related}: {samples:?}"
        );
    }
}
