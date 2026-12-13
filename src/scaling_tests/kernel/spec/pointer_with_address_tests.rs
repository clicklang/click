// Scaling tests of `src/kernel/spec/pointer_with_address_tests.rs`:
// deterministic work measured at several input sizes. Included into its
// `scaling_tests` module; see "Scaling tests" in `docs/internals/testing.md`.

use super::*;
use crate::kernel::test_terms::{int32_var, root_condition, uint64_literal};

/// The work of `with_address(p, w)` evaluated under `size` unrelated facts
/// about other words.
fn with_address_under_unrelated_facts(size: u64) -> usize {
    let _session = VerificationSession::enter();
    let mut assumptions = PureFactContext::new();
    for index in 0..size {
        assumptions = assumptions.assume_condition_field(
            root_condition::uint64_equal(
                int32_var(Variable(1_008_000 + index)),
                uint64_literal(index),
            ),
            true,
        );
    }
    let expression = with_address(
        ProgramValue::Pointer(thin(1_007_700)),
        ProgramValue::UInt64(word(1_007_701)),
    );
    let mut execution = ExecutionBudget::new();
    let mut budget = SpecEvaluation::logical(&mut execution);
    let state = ExecutionState::new();
    let (paths, work) = crate::instrumentation::measure_deterministic_work(|| {
        evaluate_spec_expression_paths_with_algebraic_bindings_in(
            SpecScope::unbound(&state, None),
            &expression,
            &assumptions,
            &mut budget,
        )
        .unwrap()
    });
    assert_eq!(paths.len(), 1);
    work
}

/// `with_address` builds its term from its operands: its work does not grow
/// with unrelated facts.
#[test]
fn with_address_ignores_unrelated_facts() {
    let costs = [8u64, 64, 512].map(with_address_under_unrelated_facts);
    for pair in costs.windows(2) {
        assert!(pair[1] <= pair[0] + 8, "{costs:?}");
    }
}

/// `depth` nested `with_address(with_address(...), w_k)` cost a constant
/// amount each: the work grows linearly with the expression.
#[test]
fn nested_with_address_grows_linearly() {
    let costs = [4u64, 8, 16].map(|depth| {
        let _session = VerificationSession::enter();
        let mut expression = SpecExpression::value(ProgramValue::Pointer(thin(1_007_800)));
        for level in 0..depth {
            expression = SpecExpression::PointerWithAddress {
                pointer: Box::new(expression),
                address: value(ProgramValue::UInt64(word(1_007_900 + level))),
            };
        }
        let (built, work) =
            crate::instrumentation::measure_deterministic_work(|| evaluated(&expression));
        let Ok(ProgramValue::Pointer(built)) = built else {
            panic!("a pointer value");
        };
        assert_eq!(
            built.integer_cast_operand(),
            Some(&crate::kernel::RetainedProgramValue::from(
                ProgramValue::UInt64(word(1_007_900 + depth - 1))
            ))
        );
        work
    });
    for pair in costs.windows(2) {
        assert!(pair[1] <= pair[0] * 5 / 2, "{costs:?}");
    }
}
