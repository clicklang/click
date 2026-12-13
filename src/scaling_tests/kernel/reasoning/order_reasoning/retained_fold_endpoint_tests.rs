use crate::kernel::test_terms::{int32_literal, int32_var, root_condition};
#[test]
fn retained_fold_affine_matching_counts_shared_dag_occurrences() {
    let mut samples = Vec::new();
    for depth in [16, 64, 256] {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let x = KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(999201));
        let y = KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(999202));
        let mut left = KernelTerm::machine_binary_shared(format, Op::Add, [x.clone(), y.clone()]);
        let mut right = KernelTerm::machine_binary_shared(format, Op::Add, [y, x]);
        for _ in 0..depth {
            left = KernelTerm::machine_binary_shared(format, Op::Add, [left.clone(), left]);
            right = KernelTerm::machine_binary_shared(format, Op::Add, [right.clone(), right]);
        }
        let left = SharedMachineIntegerTerm::from_shared(format, left).unwrap();
        let right = SharedMachineIntegerTerm::from_shared(format, right).unwrap();
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            assert_eq!(
                retained_fold_affine_form(left.operand_view()),
                retained_fold_affine_form(right.operand_view())
            );
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push(work);
    }
    for pair in samples.windows(2) {
        assert!(pair[1] <= pair[0] * 5, "{samples:?}");
    }
}

#[test]
fn affine_occurrence_counts_wrap_only_at_the_word_width() {
    let _session = VerificationSession::enter();
    let format = MachineIntegerType::Int32;
    let mut root = KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(999250));
    for _ in 0..31 {
        root = KernelTerm::machine_binary_shared(format, Op::Add, [root.clone(), root]);
    }
    let exports = KernelTermExport::machine_export_count();
    let (atoms, constant) =
        retained_fold_affine_form(crate::kernel::MachineOperandView::Shared(&root));
    assert_eq!(constant, 0);
    assert_eq!(atoms.len(), 1);
    assert_eq!(atoms.values().next(), Some(&(1u32 << 31)));
    root = KernelTerm::machine_binary_shared(format, Op::Add, [root.clone(), root]);
    let (atoms, constant) =
        retained_fold_affine_form(crate::kernel::MachineOperandView::Shared(&root));
    assert!(atoms.is_empty());
    assert_eq!(constant, 0);
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

#[test]
fn fold_endpoint_constant_spines_do_not_rewalk_growing_prefixes() {
    let mut samples = Vec::new();
    for count in [16u64, 64, 256] {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let one = int32_literal(1).with_machine_observation_type(format);
        let mut root =
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(999301));
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for index in 0..count {
                root = KernelTerm::machine_binary_shared(
                    format,
                    Op::Add,
                    [
                        root.clone(),
                        KernelTerm::variable(
                            KernelType::Program(ProgramType::Int32),
                            Variable(999302 + index),
                        ),
                    ],
                );
                let predecessor = KernelTerm::machine_binary_shared(
                    format,
                    Op::Subtract,
                    [root.clone(), one.clone()],
                );
                let wrapped =
                    KernelTerm::machine_binary_shared(format, Op::Add, [predecessor, one.clone()]);
                let left = SharedMachineIntegerTerm::from_shared(format, wrapped).unwrap();
                let right = SharedMachineIntegerTerm::from_shared(format, root.clone()).unwrap();
                let context = PureFactContext::new().assume_proposition(
                    crate::kernel::Proposition::condition_is(
                        crate::kernel::StoredConditionTerm::variable(Variable(999600 + index)),
                        true,
                    ),
                );
                assert!(fold_endpoint_terms_proven_equal(&left, &right, &context));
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
fn repeated_affine_equalities_reuse_the_previous_shared_roots() {
    let mut samples = Vec::new();
    for size in [16u64, 64, 256] {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let x = KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(999801));
        let y = KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(999802));
        let mut left = KernelTerm::machine_binary_shared(format, Op::Add, [x.clone(), y.clone()]);
        let mut right = KernelTerm::machine_binary_shared(format, Op::Add, [y, x]);
        for index in 0..size {
            let leaf = KernelTerm::variable(
                KernelType::Program(ProgramType::Int32),
                Variable(1000000 + index),
            );
            left = KernelTerm::machine_binary_shared(format, Op::Add, [left, leaf.clone()]);
            right = KernelTerm::machine_binary_shared(format, Op::Add, [right, leaf]);
        }
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..size {
                assert!(retained_fold_affine_equal(
                    crate::kernel::MachineOperandView::Shared(&left),
                    crate::kernel::MachineOperandView::Shared(&right)
                ));
                left = KernelTerm::machine_binary_shared(format, Op::Add, [left.clone(), left]);
                right = KernelTerm::machine_binary_shared(format, Op::Add, [right.clone(), right]);
            }
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push(work);
    }
    for pair in samples.windows(2) {
        assert!(pair[1] <= pair[0] * 6, "{samples:?}");
    }
}

#[test]
fn selected_endpoint_equality_looks_up_one_pair_in_growing_source_stars() {
    for format in [MachineIntegerType::Int32, MachineIntegerType::UInt64] {
        let mut samples = Vec::new();
        for count in [16u64, 64, 256] {
            let _session = VerificationSession::enter();
            let anchor = Variable(1001000);
            let mut context = PureFactContext::new();
            for index in 0..count {
                context = context.assume_condition_field(
                    StoredConditionTerm::machine_compare(
                        format,
                        CompareRelation::Equal,
                        [
                            crate::kernel::MachineOperandView::Shared(&int32_var(anchor)),
                            crate::kernel::MachineOperandView::Shared(&int32_var(Variable(
                                1001100 + index,
                            ))),
                        ],
                    ),
                    true,
                );
            }
            let root = |v| KernelTerm::variable(KernelType::Program(format.program_type()), v);
            let left = root(anchor);
            let right = root(Variable(1001100));
            let missing = root(Variable(1001500));
            let exports = KernelTermExport::machine_export_count();
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                use crate::kernel::MachineOperandView as V;
                assert!(exact_fold_endpoint_equality(
                    format,
                    V::Shared(&left),
                    V::Shared(&right),
                    &context
                ));
                assert!(!exact_fold_endpoint_equality(
                    format,
                    V::Shared(&left),
                    V::Shared(&missing),
                    &context
                ));
                if format == MachineIntegerType::UInt64 {
                    let low_word = PureFactContext::new().assume_condition_field(
                        root_condition::int32_equal(
                            int32_var(anchor),
                            int32_var(Variable(1001500)),
                        ),
                        true,
                    );
                    assert!(!exact_fold_endpoint_equality(
                        format,
                        V::Shared(&left),
                        V::Shared(&missing),
                        &low_word
                    ));
                }
            });
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            samples.push(work);
        }
        assert!(
            samples.iter().all(|work| *work <= samples[0] * 3),
            "{format:?}: {samples:?}"
        );
    }
}

#[test]
fn count_fold_split_visits_shared_contributions_by_node() {
    use crate::kernel::{KernelFold, KernelFoldIndex};
    let mut samples = Vec::new();
    for depth in [4, 16, 64] {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let accumulator = Variable(999271);
        let item = Variable(999272);
        let variable = |v| KernelTerm::variable(KernelType::Program(ProgramType::Int32), v);
        let mut contribution = variable(item);
        for _ in 0..depth {
            contribution = KernelTerm::machine_binary_shared(
                format,
                Op::Add,
                [contribution.clone(), contribution],
            );
        }
        let body = KernelTerm::machine_binary_shared(
            format,
            Op::Add,
            [variable(accumulator), contribution],
        );
        let fold = |start, end| {
            KernelFold::new(
                KernelFoldIndex::Int32,
                accumulator,
                item,
                [
                    KernelTerm::int32_literal(start),
                    KernelTerm::int32_literal(end),
                    KernelTerm::int32_literal(0),
                    body.clone(),
                ],
            )
            .unwrap()
            .into_term()
        };
        let whole = fold(0, 2);
        let split = KernelTerm::machine_binary_shared(format, Op::Add, [fold(0, 1), fold(1, 2)]);
        let facts = PureFactContext::new();
        let exports = KernelTermExport::machine_export_count();
        let (matches, work) = crate::instrumentation::measure_deterministic_work(|| {
            count_fold_split_matches(
                MachineOperandView::Shared(&whole),
                MachineOperandView::Shared(&split),
                &facts,
            )
        });
        assert!(matches);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push(work);
    }
    for pair in samples.windows(2) {
        assert!(pair[1] <= pair[0] * 5, "{samples:?}");
    }
}
