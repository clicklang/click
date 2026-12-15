#[test]
fn conservative_carrier_queries_do_not_rewalk_growing_prefixes() {
    let mut samples = Vec::new();
    for size in [16u64, 64, 256] {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let mut root =
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(998100));
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for index in 0..size {
                root = KernelTerm::machine_binary_shared(
                    format,
                    MachineBinaryOp::Add,
                    [
                        root.clone(),
                        KernelTerm::variable(
                            KernelType::Program(ProgramType::Int32),
                            Variable(998101 + index),
                        ),
                    ],
                );
                let term = IntegerTerm::Machine(
                    SharedMachineIntegerTerm::from_shared(format, root.clone()).unwrap(),
                );
                assert!(integer_carrier_in_integer(&term, Variable(998999)));
            }
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push(work);
    }
    for pair in samples.windows(2) {
        assert!(pair[1] <= pair[0] * 5, "{samples:?}");
    }
}

#[test]
fn fold_scope_keeps_retained_machine_predicate_carriers_without_export() {
    use crate::kernel::{MachineCastSpelling, StoredConditionTerm};

    let _session = VerificationSession::enter();
    let format = MachineIntegerType::Int64;
    let accumulator = Variable(998210);
    let unrelated = Variable(998211);
    let guard = KernelTerm::variable(KernelType::Bool, Variable(998212));
    let start = KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(998213));
    let fallback = KernelTerm::written_machine_literal(format, 0);
    let cast = KernelTerm::machine_cast_shared(
        MachineCastSpelling::Generic,
        MachineIntegerType::Int32,
        format,
        start,
    );
    let integer = KernelTerm::integer_to_machine(
        format,
        KernelTerm::variable(KernelType::Integer, accumulator),
    )
    .unwrap();
    let boolean = KernelTerm::bool_cast(format, guard.clone()).unwrap();
    let comparison = |a: &KernelTerm, b: &KernelTerm| {
        Proposition::condition_is(
            StoredConditionTerm::written_machine_comparison(
                format,
                CompareRelation::LessThan,
                [a, b].map(MachineOperandView::Shared),
            ),
            true,
        )
    };
    for root in [&cast, &integer, &boolean] {
        let exports = KernelTermExport::machine_export_count();
        // A compound operand can hide a registered load. Keep the binder
        // even when the visible variable belongs to another sort.
        for variable in [accumulator, unrelated] {
            assert!(proposition_mentions_integer_variable(
                &comparison(&fallback, root),
                variable
            ));
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
    let mut conditional = integer;
    let mut constructed = 0;
    let mut first_work = None;
    for depth in [16, 64, 256] {
        for _ in constructed..depth {
            conditional = KernelTerm::machine_if_shared(
                format,
                [guard.clone(), conditional, fallback.clone()],
            );
        }
        constructed = depth;
        let goal = comparison(&conditional, &fallback);
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(proposition_mentions_integer_variable(&goal, accumulator));
            assert!(proposition_mentions_integer_variable(&goal, unrelated));
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(
            work <= *first_work.get_or_insert(work) + 8,
            "{depth}: {work}"
        );
    }
    assert!(!proposition_mentions_integer_variable(
        &comparison(&fallback, &fallback),
        accumulator
    ));
}

#[test]
fn fold_item_domains_retain_growing_endpoints_at_each_width() {
    use crate::kernel::machine_integer::{Relation, comparison::structural_native_comparison_view};
    for format in [MachineIntegerType::Int32, MachineIntegerType::UInt64] {
        let mut samples = Vec::new();
        for size in [16u64, 64, 256] {
            let _session = VerificationSession::enter();
            let item = Variable(1003000);
            let mut root = KernelTerm::variable(
                KernelType::Program(format.program_type()),
                Variable(1003001),
            );
            let seed = crate::kernel::test_terms::int32_fold_endpoint(0);
            let exports = KernelTermExport::machine_export_count();
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                for index in 0..size {
                    root = KernelTerm::machine_binary_shared(
                        format,
                        MachineBinaryOp::Add,
                        [
                            root.clone(),
                            KernelTerm::variable(
                                KernelType::Program(format.program_type()),
                                Variable(1003002 + index),
                            ),
                        ],
                    );
                    let endpoint = seed
                        .with_shared_operand(
                            root.with_machine_observation_type(MachineIntegerType::Int32),
                        )
                        .unwrap();
                    let index = match format {
                        MachineIntegerType::Int32 => IntegerRangeFoldIndex::Int32 {
                            start: endpoint.clone(),
                            end: endpoint,
                        },
                        _ => IntegerRangeFoldIndex::UInt64 {
                            start: endpoint.clone(),
                            end: endpoint,
                        },
                    };
                    let (sort, guard) = integer_range_fold_item_domain(&index.into(), item);
                    assert_eq!(
                        sort,
                        if format == MachineIntegerType::Int32 {
                            Sort::ProgramInt32
                        } else {
                            Sort::ProgramInteger(format)
                        }
                    );
                    let Proposition::And(lower, upper) = guard else {
                        panic!("range guard")
                    };
                    for (part, relation, endpoint_side) in
                        [(lower, Relation::LessEqual, 0), (upper, Relation::Less, 1)]
                    {
                        let Proposition::ConditionIs(condition, true) = *part else {
                            panic!("positive guard")
                        };
                        let view =
                            structural_native_comparison_view(condition.producer_view(), true)
                                .unwrap();
                        assert_eq!(view.format, format);
                        assert_eq!(view.relation, relation);
                        assert_eq!(
                            view.operands[1 - endpoint_side].operand_view().variable(),
                            Some(&item)
                        );
                        assert_eq!(
                            view.operands[endpoint_side]
                                .operand_view()
                                .retain(format)
                                .shared_operand(),
                            Some(&root)
                        );
                    }
                }
            });
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            samples.push(work);
        }
        for pair in samples.windows(2) {
            assert!(pair[1] <= pair[0] * 5, "{format:?}: {samples:?}");
        }
    }
}

#[test]
fn offset_carrier_queries_visit_each_shared_child_once() {
    use crate::kernel::{KernelAddressOffset, StoredPointerOffset};

    let _session = VerificationSession::enter();
    for depth in [4, 8, 12, 16] {
        let mut root = KernelAddressOffset::Variable(Variable(998200))
            .into_shared()
            .unwrap();
        for _ in 0..depth {
            root = KernelAddressOffset::Add([root.clone(), root])
                .into_shared()
                .unwrap();
        }
        let offset = StoredPointerOffset::from_rewritten_root(root);
        let (carries, work) = crate::instrumentation::measure_deterministic_work(|| {
            integer_carrier_in_stored_offset(&offset, Variable(998201))
        });
        assert!(!carries);
        assert!(!offset.has_cached_native_offset());
        assert!(work <= 8 * depth, "depth={depth}, work={work}");
    }
}
