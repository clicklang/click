use super::*;

#[test]
fn growing_shared_state_comparisons_reuse_syntax_but_recheck_loads() {
    for conditional in [false, true] {
        for structural in [false, true] {
            let mut samples = Vec::new();
            for size in [8, 32, 128] {
                let _session = crate::kernel::VerificationSession::enter();
                let ty = MachineIntegerType::Int32;
                let (left_read, right_read, a, b) = load_pair(ty);
                let leaf = |read: &WrittenMachineRead, variable| {
                    if structural {
                        read.producer(ty)
                    } else {
                        KernelTerm::variable(KernelType::Program(ty.program_type()), variable)
                    }
                };
                let mut left = leaf(&left_read, a);
                let mut right = leaf(&right_read, b);
                let zero = KernelTerm::machine_word(ty, 0);
                let guard = |read: &WrittenMachineRead, variable| {
                    // A guard selects a registered name at the read site. Keep
                    // the bare variable only in the unguarded arithmetic case.
                    let operand = if structural {
                        read.producer(ty)
                    } else {
                        crate::kernel::eval::registered_scalar_read_term(&variable, ty)
                            .expect("the guard variable names the selected load")
                    };
                    KernelTerm::boolean_comparison_raw(
                        ty,
                        CompareRelation::GreaterThan,
                        [operand, zero.clone()],
                    )
                };
                let guards = [guard(&left_read, a), guard(&right_read, b)];
                if conditional {
                    left = zero.clone();
                    right = zero.clone();
                }
                let condition = |root| {
                    crate::kernel::IntegerComparisonOperator::LessEqual.condition(
                        IntegerTerm::Machine(
                            SharedMachineIntegerTerm::from_shared(ty, root).unwrap(),
                        ),
                        IntegerTerm::constant_i64(7),
                    )
                };
                let exports = KernelTermExport::machine_export_count();
                let calls = std::cell::Cell::new(0);
                let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                    for _ in 0..size {
                        for (root, guard) in [(&mut left, &guards[0]), (&mut right, &guards[1])] {
                            *root = if conditional {
                                KernelTerm::machine_if_shared(
                                    ty,
                                    [guard.clone(), root.clone(), root.clone()],
                                )
                            } else {
                                KernelTerm::machine_binary_shared(
                                    ty,
                                    MachineBinaryOp::Add,
                                    [root.clone(), zero.clone()],
                                )
                            };
                        }
                        let (l, r) = (condition(left.clone()), condition(right.clone()));
                        assert!(boolean_operands_equal_with_load_atoms(
                            l.producer_view(),
                            r.producer_view(),
                            &|_, _| {
                                calls.set(calls.get() + 1);
                                true
                            }
                        ));
                        assert!(!boolean_operands_equal_with_load_atoms(
                            l.producer_view(),
                            r.producer_view(),
                            &|_, _| {
                                calls.set(calls.get() + 1);
                                false
                            }
                        ));
                    }
                });
                // Guard imports carry structural read descriptors. A bare named
                // pair additionally retries its raw origins on refusal. Every
                // query checks authority again even when syntax is cached.
                assert_eq!(
                    calls.get(),
                    size * if structural || conditional { 2 } else { 3 }
                );
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                samples.push(work);
            }
            assert!(
                samples.windows(2).all(|p| p[1] <= p[0] * 5 + 100),
                "conditional={conditional}, structural={structural}: {samples:?}"
            );
        }
    }
}

#[test]
fn written_bound_comparisons_visit_each_pair_once_and_recheck_authority() {
    let mut samples = Vec::new();
    for depth in [8, 32, 128] {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = MachineIntegerType::Int32;
        let (left, right, _, _) = load_pair(ty);
        let [left, right] = [left, right].map(|read| {
            let mut root = read.producer(ty);
            for _ in 0..depth {
                root = KernelTerm::machine_binary_shared(
                    ty,
                    MachineBinaryOp::Add,
                    [root.clone(), root],
                );
            }
            root
        });
        let exports = KernelTermExport::machine_export_count();
        let calls = std::cell::Cell::new(0);
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for permitted in [true, false] {
                assert_eq!(
                    written_operands_equal_with_load_atoms(
                        MachineOperandView::Shared(&left),
                        MachineOperandView::Shared(&right),
                        &|_, _| {
                            calls.set(calls.get() + 1);
                            permitted
                        },
                    ),
                    permitted
                );
            }
        });
        assert_eq!(calls.get(), 2);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push(work);
    }
    assert!(samples.windows(2).all(|p| p[1] <= 5 * p[0]), "{samples:?}");
}
