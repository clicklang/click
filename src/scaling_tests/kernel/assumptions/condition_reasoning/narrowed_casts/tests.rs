// Scaling tests of `src/kernel/assumptions/condition_reasoning/narrowed_casts.rs` (module `tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

// The rule decides two bounds about the operand and visits nothing else:
// its work does not grow with unrelated facts in the context.
#[test]
fn narrowed_cast_identity_work_is_independent_of_unrelated_facts() {
    let _session = crate::kernel::VerificationSession::enter();
    use crate::kernel::test_terms::conditions;
    let x = int32_variable(170_004);
    let byte = narrowed_word(&x, Ty::UInt8);
    let exports = crate::kernel::KernelTermExport::machine_export_count();
    let mut work = Vec::new();
    for unrelated in [4u32, 64, 1024] {
        let mut context = PureFactContext::new()
            .assume_condition_field(conditions::signed_greater_equal(x.clone(), int32(0)), true)
            .assume_condition_field(conditions::signed_less_equal(x.clone(), int32(255)), true);
        for index in 0..unrelated {
            context = context.assume_condition_field(
                conditions::int32_equal(
                    int32_variable(171_000 + u64::from(index)),
                    int32(index as i32),
                ),
                true,
            );
        }
        let (carrier, cost) = crate::instrumentation::measure_deterministic_work(|| {
            context.decided_narrowed_cast_carrier(crate::kernel::MachineOperandView::Shared(&byte))
        });
        assert_eq!(carrier, Some(x.clone()));
        // Filing an equality that names the conversion relates it to
        // its operand with the same bounded decisions.
        let name = int32_variable(170_005);
        let (related, filing) = crate::instrumentation::measure_deterministic_work(|| {
            context
                .clone()
                .assume_condition_field(conditions::int32_equal(name.clone(), byte.clone()), true)
        });
        assert_eq!(
            related
                .decide_boolean_operand(conditions::int32_equal(name, x.clone()).producer_view()),
            Some(true)
        );
        work.push(cost.saturating_add(filing));
    }
    assert_eq!(
        crate::kernel::KernelTermExport::machine_export_count(),
        exports
    );
    assert!(
        work[2] <= work[0] * 2 + 16,
        "narrowed cast identity work grew with unrelated facts: {work:?}"
    );
}
