use super::*;
use crate::kernel::execution_value::WrittenOperandLeaf;
use crate::kernel::test_terms as roots;
#[test]
fn rewriting_pure_machine_calls_visits_shared_arguments_once() {
    let mut samples = Vec::new();
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::UInt64;
        let variable = Variable(1_006_322);
        let mut root = KernelTerm::variable(KernelType::Program(ProgramType::UInt64), variable);
        for _ in 0..size {
            root = KernelTerm::machine_word_call(format, "pair".into(), vec![root.clone(), root]);
        }
        let from_root = crate::kernel::proof::term_rewrite::machine_variable_root(variable);
        let to_replacement = crate::kernel::test_terms::int32_variable(1_006_323);
        let exports = KernelTermExport::machine_export_count();
        let mut rewrite = crate::kernel::proof::term_rewrite::TermRewrite::for_bits_checked(
            &from_root,
            &to_replacement,
        );
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            rewrite.shared_machine_operand(&root).unwrap()
        });
        assert_eq!(rewrite.refusal(), None);
        assert_ne!(result, root);
        assert_eq!(result.children()[0], result.children()[1]);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push(work);
    }
    assert!(
        samples[1] <= 5 * samples[0] && samples[2] <= 5 * samples[1],
        "{samples:?}"
    );
}

#[test]
fn machine_call_roots_retain_growing_shared_arguments_without_exports() {
    let mut work = Vec::new();
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let mut operand =
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(995803));
        let exports = KernelTermExport::machine_export_count();
        let (_, measured) = crate::instrumentation::measure_deterministic_work(|| {
            for index in 0..size {
                operand = KernelTerm::machine_binary_shared(
                    format,
                    MachineBinaryOp::Add,
                    [operand.clone(), operand],
                );
                let application = SharedPureApplication::intern_fixture(
                    "f".into(),
                    vec![PureFunctionArgument::from(
                        SharedMachineIntegerTerm::from_shared(format, operand.clone()).unwrap(),
                    )],
                );
                let root = KernelTermImport::default().machine_call(format, &application);
                assert_eq!(root.children()[0], operand, "prefix {index}");
                assert_eq!(
                    root.captured_machine_application().unwrap().payload_id(),
                    application.payload_id(),
                    "the already-produced payload is borrowed"
                );
                assert!(!application.has_native_call_output());
            }
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        work.push(measured);
    }
    assert!(
        work[0] > 0 && work[1] <= 5 * work[0] && work[2] <= 5 * work[1],
        "{work:?}"
    );
}

#[test]
fn common_call_numeric_identity_is_linear_cold_and_constant_warm() {
    let mut samples = Vec::new();
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let mut root =
            KernelTerm::variable(KernelType::Program(format.program_type()), Variable(995830));
        for _ in 0..size {
            root = KernelTerm::fixture_call(
                KernelType::Program(format.program_type()),
                "identity_chain".into(),
                vec![root.clone(), root],
            );
        }
        let exports = KernelTermExport::machine_export_count();
        let (identity, cold) = crate::instrumentation::measure_deterministic_work(|| {
            SharedMachineIntegerTerm::observe_shared(format, root.clone()).unwrap()
        });
        let (_, warm) = crate::instrumentation::measure_deterministic_work(|| {
            assert_eq!(
                SharedMachineIntegerTerm::observe_shared(format, root.clone()).unwrap(),
                identity
            );
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(matches!(root.node(), KernelTermNode::Call { .. }));
        samples.push((cold, warm));
    }
    for pair in samples.windows(2) {
        assert!(pair[1].0 <= 5 * pair[0].0, "{samples:?}");
        assert_eq!(pair[1].1, pair[0].1, "{samples:?}");
    }
}

#[test]
fn common_call_import_keeps_growing_shared_arguments_without_exporting() {
    let mut samples = Vec::new();
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let mut root =
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(995910));
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..size {
                let argument = SharedMachineIntegerTerm::from_shared(format, root).unwrap();
                let application = SharedPureApplication::intern_carried(
                    "imported_call".into(),
                    vec![PureFunctionArgument::from(argument)],
                    crate::kernel::DeclaredResultType::int32(),
                );
                root = KernelTermImport::default().machine_call(format, &application);
                assert!(matches!(root.node(), KernelTermNode::Call { .. }));
                assert_eq!(
                    KernelTermImport::default().machine_call(format, &application),
                    root
                );
            }
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push(work);
    }
    assert!(
        samples[1] <= 5 * samples[0] && samples[2] <= 5 * samples[1],
        "{samples:?}"
    );
}

#[test]
fn pthread_handle_leaf_lookup_is_independent_of_other_handles() {
    let mut samples = Vec::new();
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let unrelated = (0..size)
            .map(|id| KernelTerm::thread_handle(ThreadHandleId(id)))
            .collect::<Vec<_>>();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            let root = KernelTerm::thread_handle(ThreadHandleId(999001));
            let operand = MachineOperandView::Shared(&root);
            let field = operand.written_leaf().unwrap();
            assert!(root.children().is_empty());
            assert_eq!(operand.thread_handle(), Some(ThreadHandleId(999001)));
            assert_eq!(
                KernelTerm::from_written_leaf(MachineIntegerType::UInt64, field).unwrap(),
                root
            );
        });
        assert_eq!(unrelated.len(), size as usize);
        samples.push(work);
    }
    assert!(samples[0] > 0);
    assert!(
        samples.iter().all(|work| *work == samples[0]),
        "{samples:?}"
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: growing pthread handle equality stars and chains"]
fn forwarded_handle_lookup_ignores_equality_class_and_context_population() {
    use crate::kernel::{Proposition, PureFactContext};
    let mut samples = Vec::new();
    for chain in [false, true] {
        for size in [16, 64, 256] {
            let _session = crate::kernel::VerificationSession::enter();
            let handle = ThreadHandleId(998001);
            let word = crate::kernel::KernelTerm::thread_handle(handle);
            let variable = |index| roots::uint64_var(Variable(1009000 + index));
            let equality = |left, right| {
                Proposition::condition_is(roots::conditions::uint64_equal(left, right), true)
            };
            let mut facts =
                PureFactContext::new().assume_proposition(equality(variable(0), word.clone()));
            for index in 1..size {
                let source = if chain {
                    variable(index - 1)
                } else {
                    word.clone()
                };
                facts = facts.assume_proposition(equality(variable(index), source));
                facts = facts.assume_proposition(equality(
                    variable(size + index),
                    crate::kernel::KernelTerm::thread_handle(ThreadHandleId(index)),
                ));
            }
            let value = roots::uint64_value(variable(size - 1));
            let missing = roots::uint64_value(variable(4 * size));
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                assert_eq!(
                    ThreadHandleId::resolve_program_value(&value, &facts),
                    Some(handle)
                );
                assert_eq!(
                    ThreadHandleId::resolve_program_value(&missing, &facts),
                    None
                );
            });
            samples.push(work);
        }
    }
    assert!(samples[0] > 0);
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 64),
        "{samples:?}"
    );
}

#[test]
fn opaque_call_slots_scale_with_argument_count() {
    for count in [16, 64, 256] {
        let mut samples = Vec::new();
        for unrelated in [0, 128, 512] {
            let _session = crate::kernel::VerificationSession::enter();
            let _other_calls = (0..unrelated)
                .map(|i| {
                    SharedPureApplication::intern_fixture(
                        format!("unrelated_opaque_call_{i}"),
                        vec![],
                    )
                })
                .collect::<Vec<_>>();
            let argument =
                PureFunctionArgument::from(crate::kernel::test_terms::bool_literal_value(
                    crate::kernel::MachineIntegerType::UInt8,
                    2,
                ));
            let application = SharedPureApplication::intern_fixture(
                "many_opaque_arguments".into(),
                vec![argument; count],
            );
            let (root, work) = crate::instrumentation::measure_deterministic_work(|| {
                KernelTermImport::default().machine_call(MachineIntegerType::Int32, &application)
            });
            assert_eq!(root.children().len(), count);
            assert!(work <= 8 * count + 64, "count={count}, work={work}");
            samples.push(work);
        }
        assert!(
            samples.windows(2).all(|pair| pair[0] == pair[1]),
            "{samples:?}"
        );
    }
}

#[test]
fn a_retained_call_passes_its_binder_flag_to_its_parent_in_constant_work() {
    use crate::instrumentation::measure_deterministic_work;
    use crate::kernel::{StoredMachineTerm, VerificationSession};
    let _session = VerificationSession::enter();
    let ty = MachineIntegerType::Int32;
    let exports = KernelTermExport::machine_export_count();
    for arity in [2, 64, 1024] {
        let mut slots = vec![];
        for index in 0..arity {
            let variable = if index + 1 == arity {
                Variable::spec_fold_binder(0)
            } else {
                Variable(997_900 + index as u64)
            };
            slots.push(WrittenWordSlot::from(StoredMachineTerm::variable(
                ty, variable,
            )));
        }
        let (child, collect) =
            measure_deterministic_work(|| WrittenWordSlot::untyped_call("child".into(), slots));
        assert_eq!(collect, arity);
        let (parent, retain) = measure_deterministic_work(|| {
            WrittenWordSlot::untyped_call("parent".into(), [child.retained_input()])
        });
        assert_eq!(retain, 1);
        let root = KernelTerm::written_word_call(ty, "outer".into(), [parent]);
        assert!(root.mentions_binder());
        assert!(!root.node().written_call_has_native_output());
    }
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

#[test]
fn selecting_an_unsized_word_slot_is_constant_work_and_leaves_native_outputs_cold() {
    use crate::kernel::{StoredMachineTerm, VerificationSession};
    let _session = VerificationSession::enter();
    let format = MachineIntegerType::UInt8;
    for arity in [2, 64, 1024] {
        let variable = |index| Variable(990_000 + index as u64);
        let call = KernelTerm::written_word_call(
            format,
            "unsized".into(),
            (0..arity).map(|i| {
                WrittenWordSlot::rewritten_argument(roots::machine_variable(format, variable(i)))
                    .unwrap()
            }),
        );
        let stored = StoredMachineTerm::from_root(call.clone()).unwrap();
        assert_eq!(call, *stored.root().unwrap());
        {
            let root = stored.root().unwrap();
            // Indexing can inspect every producer, while their written outputs stay cold.
            let _key = root.scalar_storage_key();
            assert!(root.machine_constant_reading().is_none());
            assert!(stored.operand_view().written_leaf().is_none());
            let exports = KernelTermExport::machine_export_count();
            let selected = arity - 1;
            let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
                let (name, words) = stored.operand_view().word_call().unwrap();
                assert_eq!(name, "unsized");
                assert_eq!(words.len(), arity);
                assert!(
                    words.get(selected).and_then(MachineOperandView::variable)
                        == Some(&variable(selected))
                );
                assert!(words.get(arity).is_none());
            });
            assert_eq!(work, 1);
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            let (_, slots) = root.node().written_word_slots().unwrap();
            for (index, slot) in slots.iter().enumerate() {
                let WrittenWordSlot::Leaf(WrittenOperandLeaf::Variable(word), output) = slot else {
                    panic!("unsized variable producer")
                };
                assert_eq!(*word.variable(), variable(index));
                assert!(output.get().is_none());
            }
            let output = root.opened_written_machine().unwrap();
            let (name, arguments) = MachineOperandView::Shared(&output).word_call().unwrap();
            assert_eq!((name, arguments.len()), ("unsized", arity));
            for i in 0..arity {
                assert_eq!(arguments.get(i).unwrap().variable(), Some(&variable(i)));
            }
            assert!(!stored.has_written_output());
            assert!(!root.node().written_call_has_native_output());
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }
}

#[test]
fn predicate_views_leave_both_word_calls_cold_at_every_arity() {
    use crate::kernel::{
        BooleanOperandView, CompareRelation, OverflowOperation, VerificationSession,
    };
    for format in [MachineIntegerType::Int32, MachineIntegerType::UInt64] {
        for arity in [2, 32, 512] {
            let _session = VerificationSession::enter();
            let calls = ["predicate_left", "predicate_right"].map(|name| {
                KernelTerm::written_word_call(
                    format,
                    name.into(),
                    (0..arity).map(|i| {
                        let root = roots::machine_variable(format, Variable(1_002_010 + i));
                        WrittenWordSlot::rewritten_argument(root).unwrap()
                    }),
                )
            });
            let predicates = [
                KernelTerm::boolean_comparison_raw(format, CompareRelation::Equal, calls.clone()),
                KernelTerm::boolean_overflow_raw(
                    format,
                    OverflowOperation::Subtract,
                    calls.clone(),
                ),
            ];
            let exports = KernelTermExport::machine_export_count();
            for predicate in &predicates {
                let ((_, views), work) = crate::instrumentation::measure_deterministic_work(|| {
                    BooleanOperandView::Shared(predicate)
                        .machine_predicate()
                        .unwrap()
                });
                assert_eq!(work, 0, "{format:?}, arity {arity}");
                for (view, expected) in views.into_iter().zip(&calls) {
                    assert!(
                        matches!(view, MachineOperandView::Shared(root) if root.id() == expected.id())
                    );
                    assert!(!expected.node().written_call_has_native_output());
                }
            }
            assert_eq!(KernelTermExport::machine_export_count(), exports);
        }
    }
}

#[test]
fn machine_syntax_order_stops_at_the_first_unequal_call_argument() {
    use crate::kernel::{VerificationSession, machine_operand_syntax_cmp};
    let mut prefix_work = None;
    for size in [2, 32, 512] {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let call = |first, len| {
            let slots = (0..len).map(|i| {
                let name = if i == 0 { first } else { 1_002_605 + i };
                let argument = roots::machine_variable(format, Variable(name));
                WrittenWordSlot::untyped_call(
                    "inner_order".into(),
                    [WrittenWordSlot::rewritten_argument(argument).unwrap()],
                )
            });
            KernelTerm::written_word_call(format, "outer_order".into(), slots)
        };
        let left = call(1_002_601, size + 1);
        let right = call(1_002_602, size);
        let shorter = call(1_002_601, size);
        let order = |a, b| {
            machine_operand_syntax_cmp(MachineOperandView::Shared(a), MachineOperandView::Shared(b))
        };
        let exports = KernelTermExport::machine_export_count();
        let (result, work) =
            crate::instrumentation::measure_deterministic_work(|| order(&left, &right));
        assert!(result.is_lt());
        assert_eq!(work, *prefix_work.get_or_insert(work));
        assert!(order(&right, &left).is_gt());
        assert!(order(&left, &shorter).is_gt());
        for root in [&left, &right, &shorter] {
            assert!(!root.node().written_call_has_native_output());
            for slot in root.node().written_word_slots().unwrap().1 {
                assert!(matches!(slot, WrittenWordSlot::Call(inner) if !inner.has_native_output()));
            }
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[test]
fn nested_word_argument_selection_leaves_sibling_calls_cold() {
    use crate::kernel::{StoredMachineTerm, VerificationSession};
    let _session = VerificationSession::enter();
    let format = MachineIntegerType::UInt16;
    let x = Variable(997550);
    for arity in [2, 64, 1024] {
        let sibling = KernelTerm::written_word_call(
            format,
            "sibling".into(),
            (0..arity).map(|i| {
                WrittenWordSlot::rewritten_argument(roots::machine_variable(
                    format,
                    Variable(997560 + i as u64),
                ))
                .unwrap()
            }),
        );
        let xs = StoredMachineTerm::from_root(sibling.clone()).unwrap();
        let nested = KernelTerm::written_word_call(
            format,
            "g".into(),
            [
                xs.clone().into(),
                WrittenWordSlot::rewritten_argument(roots::machine_variable(format, x)).unwrap(),
            ],
        );
        let conditional = KernelTerm::machine_if_shared(
            format,
            [
                StoredConditionTerm::variable(Variable(997551)).kernel_operand(),
                KernelTerm::variable(KernelType::Program(format.program_type()), x),
                sibling.clone(),
            ],
        );
        let outer = KernelTerm::written_word_call(
            MachineIntegerType::Int32,
            "f".into(),
            [
                xs.into(),
                StoredMachineTerm::from_root(nested).unwrap().into(),
                StoredMachineTerm::from_root(conditional).unwrap().into(),
            ],
        );
        let exports = KernelTermExport::machine_export_count();
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            let (_, args) = MachineOperandView::Shared(&outer).word_call().unwrap();
            let (ty, selected) = args.argument(1).unwrap();
            assert_eq!(ty, Some(format));
            assert!(selected.conditional_view().is_none());
            let (_, inner) = selected.word_call().unwrap();
            let (ty, selected) = inner.argument(1).unwrap();
            assert_eq!(ty, None);
            assert_eq!(selected.variable(), Some(&x));
            let (ty, selected) = args.argument(2).unwrap();
            assert_eq!(ty, Some(format));
            let (_, [yes, _]) = selected.conditional_view().unwrap();
            assert_eq!(yes.variable(), Some(&x));
        });
        assert_eq!(work, 3);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        let (_, slots) = sibling.node().written_word_slots().unwrap();
        assert!(slots.iter().all(
            |slot| matches!(slot, WrittenWordSlot::Leaf(WrittenOperandLeaf::Variable(_), output) if output.get().is_none())
        ));
    }
}

fn click_application(name: &str, arity: u64, base: u64) -> SharedPureApplication {
    let format = MachineIntegerType::Int32;
    let arguments = (0..arity)
        .map(|index| {
            let variable = KernelTerm::variable(
                KernelType::Program(ProgramType::Int32),
                Variable(base + index),
            );
            PureFunctionArgument::from(
                SharedMachineIntegerTerm::from_shared(format, variable).unwrap(),
            )
        })
        .collect();
    SharedPureApplication::intern_carried(
        name.into(),
        arguments,
        crate::kernel::DeclaredResultType::int32(),
    )
}

#[test]
fn a_click_call_has_one_identity_through_every_entry_at_any_arity() {
    let observe_call = |format, application: &SharedPureApplication| {
        let root = KernelTermImport::default().machine_call(format, application);
        SharedMachineIntegerTerm::from_shared(format, root).unwrap()
    };
    let format = MachineIntegerType::Int32;
    let mut by_arity = Vec::new();
    for arity in [4, 16, 64] {
        let _session = crate::kernel::VerificationSession::enter();
        let application = click_application("one_identity", arity, 996_000);
        let exports = KernelTermExport::machine_export_count();
        let (call, work) = crate::instrumentation::measure_deterministic_work(|| {
            observe_call(format, &application)
        });
        let root = KernelTermImport::default().machine_call(format, &application);
        assert!(matches!(root.node(), KernelTermNode::Call { .. }));
        assert_eq!(call.identity_root(), Some(&root));
        for entry in [
            crate::kernel::SharedAddressOffset::exact_index(&root),
            SharedMachineIntegerTerm::observe_shared(format, root.clone()).unwrap(),
            SharedMachineIntegerTerm::from_shared(format, root).unwrap(),
        ] {
            assert_eq!(entry.id(), call.id(), "arity {arity}");
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        by_arity.push(work);
    }
    assert!(
        by_arity[0] > 0 && by_arity[1] <= 5 * by_arity[0] && by_arity[2] <= 5 * by_arity[1],
        "linear in arity: {by_arity:?}"
    );
    let mut by_unrelated = Vec::new();
    for unrelated in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let others = (0..unrelated)
            .map(|index| {
                observe_call(
                    format,
                    &click_application("unrelated", 4, 997_000 + 4 * index),
                )
            })
            .collect::<Vec<_>>();
        let application = click_application("one_identity", 4, 996_000);
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            observe_call(format, &application)
        });
        assert_eq!(others.len(), unrelated as usize);
        by_unrelated.push(work);
    }
    assert!(
        by_unrelated.iter().all(|work| *work == by_unrelated[0]),
        "independent of unrelated calls: {by_unrelated:?}"
    );
}
