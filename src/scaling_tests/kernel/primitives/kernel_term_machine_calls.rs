use super::*;
use crate::kernel::execution_value::WrittenOperandLeaf;
#[test]
fn rewriting_pure_machine_calls_visits_shared_arguments_once() {
    let mut samples = Vec::new();
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::UInt64;
        let variable = Variable(1_006_322);
        let from = OldMachineTerm::var(variable);
        let to = OldMachineTerm::var(Variable(1_006_323));
        let mut root = KernelTerm::variable(KernelType::Program(ProgramType::UInt64), variable);
        for _ in 0..size {
            root = KernelTerm::machine_word_call(format, "pair".into(), vec![root.clone(), root]);
        }
        let from_root = crate::kernel::proof::term_rewrite::written_source_root(&from);
        let to_replacement = crate::kernel::proof::term_rewrite::written_replacement_root(&to);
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
                    vec![PureFunctionArgument::SharedMachine(
                        SharedMachineIntegerTerm::from_shared(format, operand.clone()).unwrap(),
                    )],
                );
                let root = KernelTermImport::default().machine_call(format, &application);
                assert_eq!(root.children()[0], operand, "prefix {index}");
                assert!(
                    std::ptr::eq(
                        root.machine_conversion_leaf().unwrap(),
                        application.native_call(),
                    ),
                    "the already-produced payload is borrowed"
                );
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
                let native = OldMachineTerm::ClickFunctionApplication {
                    name: "imported_call".into(),
                    arguments: vec![PureFunctionArgument::SharedMachine(argument)],
                    declared: crate::kernel::DeclaredResultType::int32(),
                };
                root = KernelTermImport::default().machine(format, &native);
                assert!(matches!(root.node(), KernelTermNode::Call { .. }));
                assert_eq!(KernelTermImport::default().machine(format, &native), root);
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
        let mut import = KernelTermImport::default();
        let unrelated = (0..size)
            .map(|id| KernelTerm::thread_handle(ThreadHandleId(id)))
            .collect::<Vec<_>>();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            let root = KernelTerm::thread_handle(ThreadHandleId(999001));
            let field = root.retained_machine_leaf().unwrap();
            assert!(root.children().is_empty());
            assert_eq!(
                MachineOperandView::from(&field).thread_handle(),
                Some(ThreadHandleId(999001))
            );
            assert_eq!(import.machine(MachineIntegerType::UInt64, &field), root);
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
            let word = crate::kernel::KernelTerm::thread_handle(handle)
                .retained_machine_leaf()
                .unwrap();
            let variable = |index| OldMachineTerm::var(Variable(1009000 + index));
            let equality = |left, right| {
                Proposition::condition_is(StoredConditionTerm::uint64_equal(left, right), true)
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
                    crate::kernel::KernelTerm::thread_handle(ThreadHandleId(index))
                        .retained_machine_leaf()
                        .unwrap(),
                ));
            }
            let value = ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_word(
                variable(size - 1),
            ));
            let missing = ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_word(
                variable(4 * size),
            ));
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
            let argument = PureFunctionArgument::Value(ProgramValue::from_written_bool(
                OldMachineTerm::literal_word(MachineIntegerType::UInt8, 2),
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
fn selecting_an_unsized_word_slot_is_constant_work_and_leaves_native_outputs_cold() {
    use crate::kernel::{StoredMachineTerm, VerificationSession};
    let _session = VerificationSession::enter();
    let format = MachineIntegerType::UInt8;
    for arity in [2, 64, 1024] {
        let variable = |index| Variable(990_000 + index as u64);
        let call = OldMachineTerm::PureFunctionApplication {
            name: "unsized".into(),
            arguments: (0..arity)
                .map(|i| OldMachineTerm::var(variable(i)))
                .collect(),
        };
        // The import of an unsized call is the root storage holds for it.
        let stored = StoredMachineTerm::from_written_word(format, call.clone());
        assert_eq!(
            KernelTermImport::default().machine(format, &call),
            *stored.root().unwrap()
        );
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
            assert_eq!(stored.old_form(), &call);
        }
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
            (0..arity).map(|i| OldMachineTerm::var(Variable(997560 + i as u64)).into()),
        );
        let xs = StoredMachineTerm::from_root(sibling.clone()).unwrap();
        let nested = KernelTerm::written_word_call(
            format,
            "g".into(),
            [xs.clone().into(), OldMachineTerm::var(x).into()],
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

fn click_call_word(name: &str, arity: u64, base: u64) -> OldMachineTerm {
    let format = MachineIntegerType::Int32;
    let arguments = (0..arity)
        .map(|index| {
            let variable = KernelTerm::variable(
                KernelType::Program(ProgramType::Int32),
                Variable(base + index),
            );
            PureFunctionArgument::SharedMachine(
                SharedMachineIntegerTerm::from_shared(format, variable).unwrap(),
            )
        })
        .collect();
    OldMachineTerm::ClickFunctionApplication {
        name: name.into(),
        arguments,
        declared: crate::kernel::DeclaredResultType::int32(),
    }
}

#[test]
fn a_click_call_has_one_identity_through_every_entry_at_any_arity() {
    let format = MachineIntegerType::Int32;
    let mut by_arity = Vec::new();
    for arity in [4, 16, 64] {
        let _session = crate::kernel::VerificationSession::enter();
        let word = click_call_word("one_identity", arity, 996_000);
        let exports = KernelTermExport::machine_export_count();
        let (call, work) = crate::instrumentation::measure_deterministic_work(|| {
            SharedMachineIntegerTerm::intern(format, word.clone())
        });
        let root = KernelTermImport::default().machine(format, &word);
        assert!(matches!(root.node(), KernelTermNode::Call { .. }));
        assert_eq!(call.identity_root(), Some(&root));
        for entry in [
            SharedMachineIntegerTerm::index(format, word.clone()),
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
                SharedMachineIntegerTerm::intern(
                    format,
                    click_call_word("unrelated", 4, 997_000 + 4 * index),
                )
            })
            .collect::<Vec<_>>();
        let word = click_call_word("one_identity", 4, 996_000);
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            SharedMachineIntegerTerm::intern(format, word)
        });
        assert_eq!(others.len(), unrelated as usize);
        by_unrelated.push(work);
    }
    assert!(
        by_unrelated.iter().all(|work| *work == by_unrelated[0]),
        "independent of unrelated calls: {by_unrelated:?}"
    );
}
