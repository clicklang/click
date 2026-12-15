// A nonmatching literal bound rejects a condition candidate before visiting
// the candidate getter's model pointer operands.
use super::*;
use crate::kernel::test_terms as roots;

#[test]
fn rejecting_comparison_bound_ignores_unrelated_getter_payload() {
    for mirrored in [false, true] {
        let mut baseline = None;
        for size in [4, 16, 64, 256] {
            let _session = crate::kernel::VerificationSession::enter();
            let x = roots::int32_variable(9_991_011);
            let y = roots::int32_variable(9_991_012);
            let arguments = (0..size)
                .map(|index| {
                    PureFunctionArgument::Value(ProgramValue::typed_pointer(
                        Address::symbolic(Variable(9_992_000 + size * 1000 + index)),
                        ProgramType::Int32Pointer,
                    ))
                })
                .collect();
            let getter = roots::click_call(
                "selected_size",
                arguments,
                crate::kernel::DeclaredResultType::int32(),
            );
            let fact =
                roots::conditions::signed_less_equal(getter, roots::int32_literal(2147483646));
            let goal = if mirrored {
                roots::conditions::signed_greater_equal(y.clone(), x.clone())
            } else {
                roots::conditions::signed_less_equal(x.clone(), y.clone())
            };
            let context = PureFactContext::new().assume_condition_field(fact.clone(), true);
            let (matched, work) = crate::instrumentation::measure_deterministic_work(|| {
                context.stored_condition_matches(&fact, goal.producer_view())
            });
            assert!(!matched);
            if let Some(baseline) = baseline {
                assert_eq!(
                    work, baseline,
                    "{size} getter operands, mirrored={mirrored}"
                );
            } else {
                baseline = Some(work);
            }
        }
    }
}
