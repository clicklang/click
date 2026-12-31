// Scaling coverage for constant-bound selection beside earlier outcomes.

#[test]
fn signed_intervals_lower_only_new_claims_at_each_plan_size() {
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
                    let mut selected = root
                        .signed_plan_to_surface(&plan, &pairs, &spelling)
                        .unwrap();
                    // Start at the second premise. Scaling by one makes each
                    // have a duplicate, so it reports no newly added fact.
                    let plan = &mut selected.plan;
                    for _ in 0..length {
                        plan.nodes.push(SignedArithmeticStep::Scale {
                            source: plan.conclusion,
                            coefficient: SyntaxTerm::IntegerLiteral("1".into()),
                            result: premises[1].spelling.clone(),
                        });
                        plan.conclusion = plan.nodes.len() - 1;
                    }
                    ProofSearch::apply_signed_interval_composition(root, &selected)
                });
                assert!(result.unwrap().unwrap().is_complete());
                assert_eq!(
                    count, length,
                    "only the generated have claims need lowering"
                );
            }
        },
    );
}
