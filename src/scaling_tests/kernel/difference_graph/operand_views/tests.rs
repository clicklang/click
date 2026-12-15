use super::*;
use crate::kernel::test_terms as roots;
use crate::kernel::{KernelTerm, KernelType};
#[test]
fn graph_overflow_queries_visit_shared_dag_nodes_once() {
    let mut samples = Vec::new();
    for size in [8, 32, 96] {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = MachineIntegerType::Int32;
        let variable = Variable(997831);
        let mut root = KernelTerm::variable(KernelType::Program(ty.program_type()), variable);
        for _ in 0..size {
            root = KernelTerm::machine_binary_shared(
                ty,
                MachineBinaryOp::Add,
                [root.clone(), root.clone()],
            );
        }
        let operand = SharedMachineIntegerTerm::from_shared(ty, root).unwrap();
        let zero = roots::int32_literal(0);
        let query = OverflowQueryView::from_operands(
            ty,
            Op::Add,
            [operand.operand_view(), V::Shared(&zero)],
        )
        .unwrap();
        let mut graph = DifferenceGraph::new();
        graph.assume_stored_condition(
            &roots::conditions::int32_equal(roots::int32_var(variable), zero),
            true,
        );
        let before = KernelTermExport::machine_export_count();
        let (answer, work) = crate::instrumentation::measure_deterministic_work(|| {
            graph.decide_overflow_query(&query)
        });
        assert_eq!(answer, Some(false));
        assert_eq!(KernelTermExport::machine_export_count(), before);
        samples.push((size, work));
    }
    for pair in samples.windows(2) {
        let [(small, sw), (large, lw)] = pair else {
            unreachable!()
        };
        assert!(lw * small * 4 <= sw * large * 5, "{samples:?}");
    }
}

#[test]
fn graph_queries_reuse_prefixes_across_unrelated_fact_additions() {
    check_changing_context_prefixes(false);
    check_changing_context_prefixes(true);
}

fn check_changing_context_prefixes(bounded: bool) {
    use crate::kernel::machine_integer::Relation;
    use crate::kernel::machine_integer::comparison::{ComparisonOperand, NativeComparisonView};
    let mut samples = Vec::new();
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = MachineIntegerType::Int32;
        let mut root =
            KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(998301));
        let zero = roots::int32_literal(0);
        let mut graph = DifferenceGraph::new();
        if bounded {
            let base = roots::int32_var(Variable(998301));
            graph.assume_stored_condition(
                &roots::conditions::signed_less_equal(roots::int32_literal(0), base.clone()),
                true,
            );
            graph.assume_stored_condition(
                &roots::conditions::signed_less_equal(base, roots::int32_literal(10)),
                true,
            );
        }
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for i in 0..size {
                root = KernelTerm::machine_binary_shared(
                    ty,
                    MachineBinaryOp::Add,
                    [root.clone(), zero.clone()],
                );
                graph.assume_stored_condition(
                    &crate::kernel::test_terms::root_condition::int32_equal(
                        crate::kernel::test_terms::int32_var(Variable(998400 + i as u64)),
                        crate::kernel::test_terms::int32_literal(i as u32),
                    ),
                    true,
                );
                let query = NativeComparisonView {
                    format: ty,
                    relation: Relation::LessEqual,
                    operands: [
                        ComparisonOperand::Observation(
                            SharedMachineIntegerTerm::from_shared(ty, root.clone()).unwrap(),
                        ),
                        ComparisonOperand::Literal(roots::stored(roots::int32_literal(10))),
                    ],
                };
                assert_eq!(graph.decide_shared_order(&query), bounded.then_some(true));
            }
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push((size, work));
    }
    for pair in samples.windows(2) {
        assert!(pair[1].1 <= pair[0].1 * 5 + 100, "{samples:?}");
    }
}

#[test]
fn growing_shared_order_sources_are_indexed_without_exporting_prefixes() {
    use crate::kernel::machine_integer::comparison::condition_for_operand_views;
    let mut samples = Vec::new();
    for size in [32, 64, 128] {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = MachineIntegerType::Int32;
        let mut root =
            KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(998701));
        let one = roots::int32_literal(1);
        let upper = KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(998702));
        let mut graph = DifferenceGraph::new();
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..size {
                root = KernelTerm::machine_binary_shared(
                    ty,
                    MachineBinaryOp::Add,
                    [root.clone(), one.clone()],
                );
                let source = condition_for_operand_views(
                    ty,
                    CompareRelation::LessThan,
                    [V::Shared(&root), V::Shared(&upper)],
                );
                graph.assume_stored_condition(&source, true);
                assert_eq!(
                    graph.decide_shared_order(
                        &crate::kernel::machine_integer::comparison::comparison_field_view(
                            source.producer_view(),
                            true
                        )
                        .unwrap()
                    ),
                    Some(true)
                );
            }
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push((size, work));
    }
    for pair in samples.windows(2) {
        assert!(pair[1].1 <= pair[0].1 * 3 + 100, "{samples:?}");
    }
}
