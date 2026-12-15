// Candidate-count scaling for target-guided quantified equality queries.
use super::*;

#[test]
fn guided_condition_instantiation_skips_unrelated_target_variables_scaling() {
    let _session = crate::kernel::VerificationSession::enter();
    for count in [16, 128, 1024] {
        let target_term = (0..count).fold(crate::kernel::test_terms::int32_literal(0), |sum, i| {
            crate::kernel::test_terms::int32_sum(sum, variable(998_200 + i))
        });
        let target =
            crate::kernel::test_terms::root_condition::int32_equal(target_term, variable(999_500));
        // These scalars do not match any bound occurrence in the array
        // fact. None may trigger a speculative memory equality query.
        assert!(
            PureFactContext::guided_forall_condition_candidates(
                Variable(998_100),
                &body(),
                target.producer_view()
            )
            .is_empty()
        );
    }
}

#[test]
fn guided_candidates_visit_each_shared_arithmetic_pair_once() {
    use crate::kernel::{KernelTermExport, MachineBinaryOp, test_terms as t};

    let format = MachineIntegerType::Int32;
    for depth in [4, 16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let binder = Variable(998_110);
        let actual = variable(998_111);
        let condition = |leaf| {
            let sum = (0..depth).fold(leaf, |child: KernelTerm, _| {
                t::machine_binary(format, MachineBinaryOp::Add, child.clone(), child)
            });
            t::root_condition::int32_equal(sum, t::int32_literal(0))
        };
        let pattern = Proposition::condition_is(condition(t::int32_var(binder)), true);
        let target = condition(actual.clone());
        let before = KernelTermExport::machine_export_count();
        let (candidates, work) = crate::instrumentation::measure_deterministic_work(|| {
            PureFactContext::guided_forall_condition_candidates(
                binder,
                &pattern,
                target.producer_view(),
            )
        });
        assert_eq!(KernelTermExport::machine_export_count(), before);
        assert_eq!(candidates.len(), 1);
        assert_eq!(candidates.first().unwrap().root(), Some(&actual));
        // Both edges of each addition point at the same child. Unfolding
        // those edges as a tree would visit 2^depth occurrences.
        assert!(work <= 4 * depth + 48, "depth {depth}, work {work}");
    }
}
