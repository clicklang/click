// Scaling tests of `src/kernel/proof/term_rewrite/graph_condition_tests.rs`: deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

#[test]
fn graph_condition_reduction_scales_with_the_expression_not_ambient_facts() {
    for size in [16usize, 64, 256, 1024] {
        let _session = VerificationSession::enter();
        let mut graph = graph();
        for i in 0..size as u64 {
            graph.add_offset_equality(&offset(1000 + 2 * i).clone(), &offset(1001 + 2 * i).clone());
        }
        let empty = HashMap::new();
        let ((output, work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                TermRewrite::for_conditions_with_graph(&empty, &graph).bits(&choice())
            })
        });
        assert_eq!(output, OldMachineTerm::constant(7));
        assert!(work < 100, "size={size}, work={work}");
        assert!(
            map_work < 100 * (size.ilog2() as usize + 1),
            "size={size}, map work={map_work}"
        );
        let input = OldMachineTerm::ClickFunctionApplication {
            name: "many".into(),
            arguments: vec![PureFunctionArgument::Value(crate::kernel::int32(choice())); size],
            declared: crate::kernel::DeclaredResultType::int32(),
        };
        let expected = OldMachineTerm::ClickFunctionApplication {
            name: "many".into(),
            arguments: vec![
                PureFunctionArgument::Value(crate::kernel::int32(
                    OldMachineTerm::constant(7)
                ));
                size
            ],
            declared: crate::kernel::DeclaredResultType::int32(),
        };
        let (output, work) = crate::instrumentation::measure_deterministic_work(|| {
            TermRewrite::for_conditions_with_graph(&empty, &graph).bits(&input)
        });
        assert_eq!(output, expected);
        assert!(work < 100 * size, "size={size}, expression work={work}");
    }
}

#[test]
fn int32_guard_queries_ignore_unrelated_graph_equalities() {
    for size in [16u64, 64, 256, 1024] {
        let _session = VerificationSession::enter();
        let var = |id| OldMachineTerm::var(Variable(id));
        let mut graph = EqualityGraph::default();
        graph.add_int32_equality(&var(1), &var(2));
        for i in 0..size {
            graph.add_int32_equality(&var(100 + 2 * i), &var(101 + 2 * i));
        }
        let choice = OldMachineTerm::If {
            condition: StoredConditionTerm::int32_equal(var(1), var(2)),
            then_term: Box::new(OldMachineTerm::constant(7)),
            else_term: Box::new(OldMachineTerm::constant(0)),
        };
        let empty = HashMap::new();
        let ((output, work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                TermRewrite::for_conditions_with_graph(&empty, &graph).bits(&choice)
            })
        });
        assert_eq!(output, OldMachineTerm::constant(7));
        assert!(work < 100, "size={size}, work={work}");
        assert!(
            map_work < 100 * (size.ilog2() as usize + 1),
            "size={size}, map work={map_work}"
        );
    }
}
