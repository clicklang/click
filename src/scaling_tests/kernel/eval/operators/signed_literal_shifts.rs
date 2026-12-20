use super::*;
use crate::kernel::test_terms::{int32_literal, int32_var, root_condition};

#[test]
fn signed_shift_headroom_uses_indexed_operand_extrema() {
    let count = int32_var(Variable(974_001));
    let left = int32_var(Variable(974_002));
    for related in [false, true] {
        let samples = [4, 16, 64].map(|size| {
            let mut facts = PureFactContext::new()
                .assume_condition_field(
                    root_condition::signed_less_equal(left.clone(), int32_literal(3)),
                    true,
                )
                .assume_condition_field(
                    root_condition::signed_less_than(count.clone(), int32_literal(16)),
                    true,
                );
            for index in 0..size {
                let value = if related {
                    count.clone()
                } else {
                    int32_var(Variable(974_100 + u64::from(index)))
                };
                facts = facts.assume_condition_field(
                    root_condition::signed_less_equal(value, int32_literal(100 + index)),
                    true,
                );
            }
            let (fits, work) = crate::instrumentation::measure_deterministic_work(|| {
                signed_shift_fits_from_bounds(
                    MachineIntegerType::Int32,
                    MachineOperandView::Shared(&left),
                    MachineOperandView::Shared(&count),
                    false,
                    &facts,
                    &ExecutionFacts::new(),
                )
            });
            assert!(fits);
            work
        });
        // Key lookups can take slightly different work across index shapes.
        let minimum = samples.iter().copied().min().unwrap();
        assert!(
            samples.iter().all(|&work| work <= minimum + 4),
            "{related}: {samples:?}"
        );
    }
}

#[test]
fn signed_shift_headroom_uses_indexed_expression_guards() {
    let count = int32_var(Variable(975_001));
    let assumptions = PureFactContext::new();
    let one = int32_literal(1);
    for related in [false, true] {
        let samples = [4, 16, 64].map(|size| {
            let mut guards = ExecutionFacts::new();
            guards.ensure_indexed();
            guards.push(ExecutionPureFact::new(Proposition::condition_is(
                root_condition::signed_less_than(count.clone(), int32_literal(16)),
                true,
            )));
            for index in 0..size {
                let value = if related {
                    count.clone()
                } else {
                    int32_var(Variable(975_100 + u64::from(index)))
                };
                guards.push(ExecutionPureFact::new(Proposition::condition_is(
                    root_condition::signed_less_equal(value, int32_literal(100 + index)),
                    true,
                )));
            }
            let (fits, work) = crate::instrumentation::measure_deterministic_work(|| {
                signed_shift_fits_from_bounds(
                    MachineIntegerType::Int32,
                    MachineOperandView::Shared(&one),
                    MachineOperandView::Shared(&count),
                    false,
                    &assumptions,
                    &guards,
                )
            });
            assert!(fits);
            work
        });
        let minimum = samples.iter().copied().min().unwrap();
        assert!(
            samples.iter().all(|&work| work <= minimum + 4),
            "{related}: {samples:?}"
        );
    }
}
