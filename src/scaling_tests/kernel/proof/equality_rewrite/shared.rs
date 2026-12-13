#[test]
fn exact_rewrite_keeps_cold_and_growing_shared_goals() {
    for ty in [T::Int32, T::UInt64] {
        for fold in [false, true] {
            for prefixes in [false, true] {
                let mut samples = Vec::new();
                for size in [16, 64, 256] {
                    let _session = VerificationSession::enter();
                    let x = Variable(1006300);
                    let y = Variable(1006301);
                    let mut root = KernelTerm::variable(KernelType::Program(ty.program_type()), x);
                    let mut expected =
                        KernelTerm::variable(KernelType::Program(ty.program_type()), y);
                    let goal = |root: KernelTerm| {
                        let value = if fold {
                            let start = SharedIntegerRangeEndpoint::intern(OldMachineTerm::var(x))
                                // The endpoint wrapper currently uses an Int32
                                // observation tag even for UInt64 fold syntax.
                                .with_shared_operand(root.with_machine_observation_type(T::Int32))
                                .unwrap();
                            let end = SharedIntegerRangeEndpoint::intern(OldMachineTerm::var(
                                Variable(1006303),
                            ));
                            IntegerTerm::RangeFold {
                                index: if ty == T::Int32 {
                                    IntegerRangeFoldIndex::Int32 { start, end }
                                } else {
                                    IntegerRangeFoldIndex::UInt64 { start, end }
                                },
                                initial: IntegerTerm::Constant(0.into()).into(),
                                accumulator: Variable(1006304),
                                item: Variable(1006305),
                                body: IntegerTerm::Variable(Variable(1006304)).into(),
                            }
                        } else {
                            IntegerTerm::Machine(
                                SharedMachineIntegerTerm::from_shared(ty, root).unwrap(),
                            )
                        };
                        Proposition::condition_is(
                            crate::kernel::IntegerComparisonOperator::Equal.written(
                                value.into(),
                                IntegerTerm::Variable(Variable(1006302)).into(),
                            ),
                            true,
                        )
                    };
                    let equality = Proposition::condition_is(
                        crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                            if ty == T::Int32 { T::Int32 } else { T::Int64 },
                            CompareRelation::Equal,
                            [
                                crate::kernel::MachineOperandView::Old(&OldMachineTerm::var(x)),
                                crate::kernel::MachineOperandView::Old(&OldMachineTerm::var(y)),
                            ],
                        ),
                        true,
                    );
                    let exports = KernelTermExport::machine_export_count();
                    let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                        for i in 0..size {
                            root = KernelTerm::machine_binary_shared(
                                ty,
                                O::Add,
                                [root.clone(), root.clone()],
                            );
                            expected = KernelTerm::machine_binary_shared(
                                ty,
                                O::Add,
                                [expected.clone(), expected.clone()],
                            );
                            if prefixes || i + 1 == size {
                                let rewritten =
                                    super::super::super::rewrite_with_admitted_equality_as_written(
                                        &goal(root.clone()),
                                        &equality,
                                    )
                                    .unwrap();
                                assert_eq!(rewritten, goal(expected.clone()));
                            }
                        }
                    });
                    assert_eq!(KernelTermExport::machine_export_count(), exports);
                    samples.push(work);
                }
                for pair in samples.windows(2) {
                    assert!(
                        pair[1] <= pair[0] * 5,
                        "{ty:?}, fold={fold}, prefixes={prefixes}: {samples:?}"
                    );
                }
            }
        }
    }
}

#[test]
fn opaque_replacement_rewrites_keep_cold_dags_shared() {
    for exact in [false, true] {
        for ty in [T::Int32, T::UInt64] {
            let mut samples = Vec::new();
            for size in [16, 64, 256] {
                let _session = VerificationSession::enter();
                let x = OldMachineTerm::var(Variable(1006500));
                let to = OldMachineTerm::If {
                    condition: crate::kernel::StoredConditionTerm::variable(Variable(1006501)),
                    then_term: x.clone().into(),
                    else_term: OldMachineTerm::var(Variable(1006502)).into(),
                };
                let mut root = imported(ty, &x);
                for _ in 0..size {
                    root = KernelTerm::machine_binary_shared(ty, O::Add, [root.clone(), root]);
                }
                let input = IntegerTerm::Machine(
                    SharedMachineIntegerTerm::from_shared(ty, root.clone()).unwrap(),
                );
                let exports = KernelTermExport::machine_export_count();
                let (mut result, work) = crate::instrumentation::measure_deterministic_work(|| {
                    if exact {
                        let x_root = crate::kernel::proof::term_rewrite::written_source_root(&x);
                        let to_replacement =
                            crate::kernel::proof::term_rewrite::written_replacement_root(&to);
                        rewrite(&root, &x_root, &to_replacement, |leaf, format| {
                            super::super::super::rewrite_term_at(leaf, format, &x, &to)
                        })
                        .unwrap()
                    } else {
                        let x_root = crate::kernel::proof::term_rewrite::written_source_root(&x);
                        let to_replacement =
                            crate::kernel::proof::term_rewrite::written_replacement_root(&to);
                        let mut rewrite =
                            crate::kernel::proof::term_rewrite::TermRewrite::for_bits_checked(
                                &x_root,
                                &to_replacement,
                            );
                        let IntegerTerm::Machine(value) = rewrite.integer(&input) else {
                            panic!("observation")
                        };
                        assert!(rewrite.refusal().is_none());
                        value.shared_operand().unwrap().clone()
                    }
                });
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                for _ in 0..size {
                    let KernelTermNode::MachineBinary { arguments, .. } = result.node() else {
                        panic!("shared sum")
                    };
                    assert_eq!(arguments[0], arguments[1]);
                    result = arguments[0].clone();
                }
                assert_eq!(KernelTermExport::machine(&result).unwrap(), to);
                samples.push(work);
            }
            for pair in samples.windows(2) {
                assert!(pair[1] <= pair[0] * 5, "exact={exact}, {ty:?}: {samples:?}");
            }
        }
    }
}

#[test]
fn opaque_sources_match_growing_sources_and_shared_goals_linearly() {
    for exact in [false, true] {
        for hit in [false, true] {
            let mut samples = Vec::new();
            for size in [16, 64, 256] {
                let _session = VerificationSession::enter();
                let ty = T::Int32;
                let leaf = OldMachineTerm::If {
                    condition: crate::kernel::StoredConditionTerm::variable(Variable(1006700)),
                    then_term: OldMachineTerm::var(Variable(1006701)).into(),
                    else_term: OldMachineTerm::var(Variable(1006702)).into(),
                };
                let mut source = leaf.clone();
                for n in 0..size {
                    source =
                        OldMachineTerm::add(source, OldMachineTerm::var(Variable(1006800 + n)));
                }
                let mut root = retained(ty, if hit { &source } else { &leaf });
                let to = OldMachineTerm::var(Variable(1006703));
                let mut expected = if hit { imported(ty, &to) } else { root.clone() };
                for _ in 0..size {
                    root = KernelTerm::machine_binary_shared(ty, O::Add, [root.clone(), root]);
                    expected =
                        KernelTerm::machine_binary_shared(ty, O::Add, [expected.clone(), expected]);
                }
                let input = IntegerTerm::Machine(
                    SharedMachineIntegerTerm::from_shared(ty, root.clone()).unwrap(),
                );
                let exports = KernelTermExport::machine_export_count();
                let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
                    if exact {
                        let source_root =
                            crate::kernel::proof::term_rewrite::written_source_root(&source);
                        let to_replacement =
                            crate::kernel::proof::term_rewrite::written_replacement_root(&to);
                        rewrite(&root, &source_root, &to_replacement, |leaf, format| {
                            super::super::super::rewrite_term_at(leaf, format, &source, &to)
                        })
                        .unwrap()
                    } else {
                        let source_root =
                            crate::kernel::proof::term_rewrite::written_source_root(&source);
                        let to_replacement =
                            crate::kernel::proof::term_rewrite::written_replacement_root(&to);
                        let mut rewrite =
                            crate::kernel::proof::term_rewrite::TermRewrite::for_bits_checked(
                                &source_root,
                                &to_replacement,
                            );
                        let IntegerTerm::Machine(value) = rewrite.integer(&input) else {
                            panic!("observation")
                        };
                        assert!(rewrite.refusal().is_none());
                        value.shared_operand().unwrap().clone()
                    }
                });
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                assert_eq!(result, expected);
                samples.push(work);
            }
            for pair in samples.windows(2) {
                assert!(
                    pair[1] <= pair[0] * 5,
                    "exact={exact}, hit={hit}: {samples:?}"
                );
            }
        }
    }
}

/// Rewriting by an equality whose source no leaf mentions costs the same
/// work per leaf whatever the term's size, and exports nothing.
#[test]
fn unrelated_leaf_rewrite_is_linear_in_the_leaves() {
    let mut work = Vec::new();
    for leaves in [8u64, 16, 32] {
        let _session = VerificationSession::enter();
        let root = variable_sum(997_000, leaves);
        let from = KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(998_000));
        let to = KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(998_001));
        let leaf = super::super::super::written_leaf_rewrite(&from, &to);
        let conversions = crate::omt_census::conversion_count();
        let (result, measured) = crate::instrumentation::measure_deterministic_work(|| {
            rewrite(&root, &from, &to, &leaf).unwrap()
        });
        assert_eq!(result, root);
        assert_eq!(crate::omt_census::conversion_count(), conversions);
        work.push(measured);
    }
    // Equal increments per doubling of the leaves.
    assert_eq!(work[2] - work[1], 2 * (work[1] - work[0]), "{work:?}");
}
