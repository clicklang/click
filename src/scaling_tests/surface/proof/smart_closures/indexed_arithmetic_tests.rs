// Scaling coverage for constant-bound selection beside earlier outcomes.

#[test]
fn signed_intervals_check_each_plan_size_without_reinterpreting_claims() {
    use super::*;
    use crate::surface::proof::surface_lowering::count_lowerings;

    native_observation_tests::with_goal(
        "theorem selected(x: int32, y: int32) {
            requires y <= 3;
            requires x <= 10;
            ensures x <= 10;
        }",
        |root, premises| {
            let goal = root.goal().unwrap();
            let spelling = root.goal_spelling().unwrap();
            let kernels = premises
                .iter()
                .map(|p| p.kernel.clone())
                .collect::<Vec<_>>();
            let pairs = premises
                .iter()
                .map(|p| (p.kernel.clone(), p.spelling.clone()))
                .collect::<Vec<_>>();
            let plan = plan_arithmetic(ArithmeticEngine::SignedInt32WithWeakening, goal, &kernels)
                .and_then(ArithmeticPlan::signed_int32)
                .unwrap();
            for length in [0, 1, 8, 32] {
                let (result, count) = count_lowerings(|| {
                    let mut plan = plan.clone();
                    // Scaling by one repeats the same checked fact. Its index is
                    // in the original plan even when no new fact gets published.
                    let result =
                        crate::kernel::proof::signed_arithmetic::signed_arithmetic_claim(goal)
                            .unwrap();
                    for _ in 0..length {
                        plan.nodes.push(SignedArithmeticNode::Scale {
                            source: plan.conclusion,
                            coefficient: BigInt::from(1),
                            result: result.clone(),
                        });
                        plan.conclusion = plan.nodes.len() - 1;
                    }
                    ProofSearch::apply_signed_interval_composition(root, &plan, &pairs, &spelling)
                });
                assert!(result.unwrap().unwrap().is_complete());
                assert_eq!(count, 0, "typed steps should not need lowering");
            }
        },
    );
}
