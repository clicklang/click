use super::*;
use crate::kernel::{
    KernelTerm,
    test_terms::{self as terms, root_condition as guards},
};
#[test]
fn native_order_sources_do_not_add_native_query_work() {
    use crate::kernel::machine_integer::comparison::condition_for_operand_views;
    use crate::kernel::{KernelTermExport, MachineOperandView as V};
    for size in [4u64, 32, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut index = ObservationComparisons::default();
        let mut context = PureFactContext::new();
        let bound = terms::int32_literal(1000);
        let operand_at = |id: u64| {
            terms::machine_binary(
                MachineIntegerType::Int32,
                crate::kernel::MachineBinaryOp::Add,
                terms::int32_var(Variable(989_200 + id)),
                terms::int32_literal(1),
            )
        };
        for id in 0..size {
            context = context.assume_condition_field(
                guards::signed_less_than(operand_at(id), bound.clone()),
                true,
            );
            index.adjust(
                &guards::signed_less_than(operand_at(id), bound.clone()),
                true,
            );
        }
        let operand = operand_at(0);
        let native = guards::signed_less_than(operand.clone(), bound.clone());
        let equality = guards::int32_equal(operand.clone(), bound.clone());
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            // Native premises already have their own lookup. This bucket
            // must not add comparison-reading work to those queries.
            assert!(index.source(native.producer_view(), true).is_none());
            assert!(index.source(native.producer_view(), false).is_none());
            index.adjust(&equality, true);
        });
        assert_eq!(work, 0, "{size} native order sources");
        let root = operand;
        let shared = condition_for_operand_views(
            MachineIntegerType::Int32,
            CompareRelation::LessThan,
            [V::Shared(&root), V::Shared(&bound)],
        );
        assert_eq!(
            context.selected_comparison_source(shared.producer_view(), true),
            Some(&Proposition::condition_is(native, true))
        );
        assert!(
            context
                .selected_comparison_source(shared.producer_view(), false)
                .is_none()
        );

        let shared_equality = condition_for_operand_views(
            MachineIntegerType::Int32,
            CompareRelation::Equal,
            [V::Shared(&root), V::Shared(&bound)],
        );
        let without_orders =
            PureFactContext::new().assume_condition_field(shared_equality.clone(), true);
        context = context.assume_condition_field(shared_equality.clone(), true);
        // Warm the syntax identities equally; the only difference is the
        // unrelated native order bucket, which cannot answer equalities.
        assert!(
            without_orders
                .selected_comparison_source(shared_equality.producer_view(), true)
                .is_some()
        );
        assert!(
            context
                .selected_comparison_source(shared_equality.producer_view(), true)
                .is_some()
        );
        let (_, baseline) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(
                without_orders
                    .selected_comparison_source(shared_equality.producer_view(), true)
                    .is_some()
            );
        });
        let (_, alongside_orders) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(
                context
                    .selected_comparison_source(shared_equality.producer_view(), true)
                    .is_some()
            );
        });
        assert_eq!(
            alongside_orders, baseline,
            "{size} irrelevant native orders"
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

// These tests exercise explicit Integer observations against native sources.
// Direct machine call comparisons now preserve their native fact form.
fn observed_call_condition(
    format: MachineIntegerType,
    relation: CompareRelation,
    root: &crate::kernel::KernelTerm,
    bound: &KernelTerm,
) -> StoredConditionTerm {
    let left = IntegerTerm::Machine(
        crate::kernel::SharedMachineIntegerTerm::observe_shared(format, root.clone()).unwrap(),
    );
    let right = IntegerTerm::from_machine(format, crate::kernel::MachineOperandView::Shared(bound))
        .unwrap();
    match relation {
        CompareRelation::Equal => {
            crate::kernel::IntegerComparisonOperator::Equal.condition(left, right)
        }
        CompareRelation::LessThan => {
            crate::kernel::IntegerComparisonOperator::LessThan.condition(left, right)
        }
        _ => unreachable!(),
    }
}

#[test]
fn common_call_sources_preserve_identity_polarity_and_branch_authority() {
    use crate::kernel::{KernelTermExport, KernelTermImport, SharedPureApplication};
    for format in [
        MachineIntegerType::Int32,
        MachineIntegerType::UInt32,
        MachineIntegerType::Int64,
        MachineIntegerType::UInt64,
    ] {
        let _session = crate::kernel::VerificationSession::enter();
        let application = SharedPureApplication::intern_declared(
            "fact_call".into(),
            vec![],
            crate::kernel::DeclaredResultType::int32(),
        );
        let root = KernelTermImport::default().machine_call(format, &application);
        let bound = KernelTerm::machine_word(format, 7);
        for relation in [CompareRelation::Equal, CompareRelation::LessThan] {
            let written = StoredConditionTerm::machine_compare(
                format,
                relation,
                [
                    crate::kernel::MachineOperandView::Shared(&root),
                    crate::kernel::MachineOperandView::Shared(&bound),
                ],
            );
            let shared = observed_call_condition(format, relation, &root, &bound);
            for (source, query) in [(&written, &shared), (&shared, &written)] {
                for truth in [false, true] {
                    let parent = PureFactContext::new();
                    let child = parent.clone().assume_condition_field(source.clone(), truth);
                    let exports = KernelTermExport::machine_export_count();
                    assert_eq!(
                        child.selected_comparison_source(query.producer_view(), truth),
                        Some(&Proposition::condition_is(source.clone(), truth))
                    );
                    assert!(
                        child
                            .selected_comparison_source(query.producer_view(), !truth)
                            .is_none()
                    );
                    assert!(
                        parent
                            .selected_comparison_source(query.producer_view(), truth)
                            .is_none()
                    );
                    assert_eq!(KernelTermExport::machine_export_count(), exports);
                }
            }
        }
    }
}

#[test]
fn common_call_fact_queries_do_not_scan_growing_source_buckets() {
    use crate::kernel::{KernelTermExport, KernelTermImport, SharedPureApplication};
    let mut samples = Vec::new();
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let application = SharedPureApplication::intern_fixture("indexed_call".into(), vec![]);
        let root = KernelTermImport::default().machine_call(format, &application);
        let mut context = PureFactContext::new();
        for n in 1..=size {
            context = context.assume_condition_field(
                guards::signed_less_than(root.clone(), terms::int32_literal(n)),
                true,
            );
            context = context.assume_condition_field(
                crate::kernel::test_terms::root_condition::signed_less_than(
                    crate::kernel::test_terms::int32_var(Variable(995840 + n as u64)),
                    crate::kernel::test_terms::int32_literal(n),
                ),
                true,
            );
        }
        let bound = terms::int32_literal(1);
        let query = observed_call_condition(format, CompareRelation::LessThan, &root, &bound);
        assert!(
            context
                .selected_comparison_source(query.producer_view(), true)
                .is_some()
        );
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(
                context
                    .selected_comparison_source(query.producer_view(), true)
                    .is_some()
            );
            assert!(
                context
                    .selected_comparison_source(query.producer_view(), false)
                    .is_none()
            );
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 16),
        "{samples:?}"
    );
}

#[test]
fn cancelled_compound_lookup_ignores_unrelated_facts_without_exports() {
    use crate::kernel::machine_integer::comparison::retained_arithmetic_comparison;
    use crate::kernel::{KernelTermExport, MachineBinaryOp};
    let fact = |id: u64, shared: bool| {
        let sum = terms::machine_binary(
            MachineIntegerType::Int32,
            MachineBinaryOp::Add,
            terms::int32_var(Variable(992_000 + id)),
            terms::int32_literal(1),
        );
        let leaf = |bound| {
            let native = guards::int32_equal(sum.clone(), terms::int32_literal(bound));
            Proposition::condition_is(
                if shared {
                    retained_arithmetic_comparison(native.producer_view()).unwrap()
                } else {
                    native
                },
                true,
            )
        };
        Proposition::Or(Box::new(leaf(0)), Box::new(leaf(1)))
    };
    for shared_source in [false, true] {
        let mut costs = Vec::new();
        for size in [8, 16, 32, 64] {
            let _session = crate::kernel::VerificationSession::enter();
            let mut context = PureFactContext::new();
            for id in 0..size {
                context = context.assume_proposition(fact(id, shared_source));
            }
            let query = fact(0, !shared_source);
            let missing = fact(1000, !shared_source);
            let exports = KernelTermExport::machine_export_count();
            let (found, work) =
                crate::instrumentation::measure_deterministic_work(|| context.proves_exact(&query));
            let (miss, miss_work) = crate::instrumentation::measure_deterministic_work(|| {
                context.proves_exact(&missing)
            });
            assert!(found);
            assert!(!miss);
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            costs.push((work, miss_work));
        }
        assert!(
            costs[0].0 > 0 && costs[0].1 > 0 && costs.iter().all(|cost| *cost == costs[0]),
            "{costs:?}"
        );
    }
}

#[test]
fn compound_native_sum_cancellation_reads_selected_operands_once() {
    use crate::kernel::{KernelTermExport, MachineBinaryOp};
    let mut costs = Vec::new();
    for size in [8, 16, 32, 64] {
        let _session = crate::kernel::VerificationSession::enter();
        let sum = |id| {
            (0..size).fold(terms::int32_var(Variable(id)), |left, _| {
                terms::machine_binary(
                    MachineIntegerType::Int32,
                    MachineBinaryOp::Add,
                    left,
                    terms::int32_literal(1),
                )
            })
        };
        let source =
            Proposition::condition_is(guards::int32_equal(sum(996_000), sum(996_001)), true);
        let reduced = Proposition::condition_is(
            crate::kernel::test_terms::root_condition::int32_equal(
                crate::kernel::test_terms::int32_var(Variable(996_000)),
                crate::kernel::test_terms::int32_var(Variable(996_001)),
            ),
            true,
        );
        let exports = KernelTermExport::machine_export_count();
        let (actual, work) =
            crate::instrumentation::measure_deterministic_work(|| PropositionKey::new(&source));
        assert_eq!(actual, PropositionKey::new(&reduced));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        costs.push(work);
    }
    assert!(
        costs[0] > 0 && costs.windows(2).all(|pair| pair[1] <= pair[0] * 3),
        "{costs:?}"
    );
}
