use super::*;
use crate::kernel::VerificationSession;
use crate::kernel::primitives::WrittenWordSlot;
use crate::kernel::test_terms::*;
use std::hash::{Hash, Hasher};

fn hash(value: &impl Hash) -> u64 {
    let mut state = std::collections::hash_map::DefaultHasher::new();
    value.hash(&mut state);
    state.finish()
}

#[test]
fn boxed_float_call_keys_leave_the_legacy_word_cold() {
    use crate::kernel::{FloatBinaryOperator, KernelFloatType, ScalarStorageKey};

    let _session = VerificationSession::enter();
    for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
        let left = KernelTerm::variable(
            KernelType::Program(format.program_type()),
            Variable(998_930),
        );
        let right = KernelTerm::variable(
            KernelType::Program(format.program_type()),
            Variable(998_931),
        );
        let producer = KernelTerm::float_binary(
            format,
            FloatBinaryOperator::Subtract,
            [left.clone(), right.clone()],
        )
        .unwrap();
        let reversed =
            KernelTerm::float_binary(format, FloatBinaryOperator::Subtract, [right, left]).unwrap();
        let call = |operand| {
            SharedPureApplication::intern_fixture(
                "boxed_float_storage_input".into(),
                vec![PureFunctionArgument::from(format.retain(operand))],
            )
        };
        let written = call(producer);
        let reversed = call(reversed);
        let exports = KernelTermExport::float_export_count();
        let key = ScalarStorageKey::captured_call(&written);
        assert_eq!(KernelTermExport::float_export_count(), exports);
        for (call, expected) in [(&written, true), (&reversed, false)] {
            assert_eq!(
                key.matches_call(call.name(), call.argument_views()),
                expected
            );
            assert!(!call.has_written_scalar_argument_output(0));
            assert!(!call.has_native_call_output());
        }
        assert_eq!(KernelTermExport::float_export_count(), exports);
    }
}

#[test]
fn typed_call_result_keys_keep_argument_carriers_without_a_written_call() {
    use crate::kernel::{DeclaredResultType, KernelType, PureFunctionArgument};
    let _session = VerificationSession::enter();
    let name = "typed_storage_call";
    let id = Variable(998916);
    let application = crate::kernel::SharedPureApplication::intern_carried(
        name.into(),
        vec![PureFunctionArgument::from(int32_value(int32_var(id)))],
        DeclaredResultType::int32(),
    );
    let source = crate::kernel::KernelTermImport::click_call_root(
        crate::kernel::MachineIntegerType::Int32,
        &application,
    );
    let key = |root: &KernelTerm| {
        storage_keys::ProgramStorageKey::for_value(&ExecutionValue::from(root.clone()))
    };
    let exports = KernelTermExport::machine_export_count();
    let expected = key(&source);
    for ty in [ProgramType::Int32, ProgramType::UInt32] {
        let call = KernelTerm::fixture_call(
            KernelType::Program(ProgramType::Int32),
            name.into(),
            vec![KernelTerm::variable(KernelType::Program(ty), id)],
        );
        assert_eq!(key(&call) == expected, ty == ProgramType::Int32);
        assert!(!call.has_exported_machine_leaf());
    }
    assert!(
        !source
            .captured_machine_application()
            .unwrap()
            .has_native_call_output()
    );
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

#[test]
fn captured_machine_call_keys_leave_each_complete_written_output_cold() {
    for exact_first in [false, true] {
        let _session = VerificationSession::enter();
        let point = ExecutionState::new()
            .begin_function_entry_memory()
            .program_point();
        let pointer = ProgramValue::Pointer(Pointer::new(
            Address::symbolic(Variable(998915)),
            ProgramType::Int32Pointer,
        ));
        let keys = [exact_first, !exact_first].map(|exact| {
            let point = if exact {
                point.clone().for_exact_read()
            } else {
                point.clone().for_indexed_cell_read()
            };
            let arguments = vec![
                PureFunctionArgument::from(crate::kernel::float64(
                    crate::kernel::FloatWord::uint64_bits(0x7ff8_0000_0000_0021),
                )),
                PureFunctionArgument::ArrayRef {
                    point: Some(point.clone()),
                    pointer: pointer.clone(),
                    element_type: ProgramType::Int32,
                },
            ];
            let application =
                SharedPureApplication::intern_fixture("stored_capture".into(), arguments.clone());
            let root =
                KernelTermImport::default().machine_call(MachineIntegerType::Int32, &application);
            assert_eq!(
                root.captured_machine_application().unwrap().payload_id(),
                application.payload_id()
            );
            let key = storage_keys::ProgramStorageKey::for_value(&ExecutionValue::from(root));
            let expected = ProgramValue::machine_call(
                MachineIntegerType::Int32,
                "stored_capture".into(),
                arguments,
            )
            .unwrap();
            let expected = storage_keys::ProgramStorageKey::native(&expected);
            assert_eq!(key.cmp(&expected), std::cmp::Ordering::Equal);
            assert_eq!(hash(&key), hash(&expected));
            assert!(!application.has_native_call_output());
            let (captured, work) =
                crate::instrumentation::measure_deterministic_work(|| application.argument(1));
            assert_eq!(work, 0);
            let PureFunctionArgument::ArrayRef {
                point: Some(selected),
                ..
            } = captured
            else {
                panic!("selected array read");
            };
            assert!(!application.has_native_call_output());
            assert!(selected.written_read_key() == point.written_read_key());
            key
        });
        assert_eq!(keys[0], keys[1]);
    }
}

#[test]
fn stored_float_words_keep_exact_literal_bits_and_the_selected_operation() {
    let _session = VerificationSession::enter();
    for (format, carrier, bits) in [
        (
            KernelFloatType::Float32,
            MachineIntegerType::UInt32,
            0x7fc0_0001u128,
        ),
        (
            KernelFloatType::Float64,
            MachineIntegerType::UInt64,
            0x7ff8_0000_0000_0001,
        ),
    ] {
        let literal = format.written_literal(carrier, bits);
        let operation = KernelTerm::float_negate(format, literal.clone()).unwrap();
        let variable =
            KernelTerm::variable(KernelType::Program(format.program_type()), Variable(997550));
        for producer in [operation, literal, variable] {
            let original = format.retain(producer.clone());
            let stored = RetainedProgramValue::from(original.clone());
            let recorded = stored.root().expect("typed float producer");
            assert_eq!(recorded.id(), producer.id());
            assert_eq!(stored.storage_key(), &ProgramStorageKey::native(&original));
            assert_eq!(stored.old_form(), &original);
        }
    }
}

#[test]
fn float_storage_keys_keep_the_selected_conditional_read() {
    for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
        for exact_first in [false, true] {
            let _session = VerificationSession::enter();
            let point = ExecutionState::new()
                .begin_function_entry_memory()
                .program_point();
            let source = Address::symbolic(Variable(998956));
            let target = Address::symbolic(Variable(998957));
            let extra = Address::symbolic(Variable(998958));
            let guard = crate::kernel::StoredConditionTerm::variable(Variable(998959));
            let (carrier, bits) = match format {
                KernelFloatType::Float32 => (MachineIntegerType::UInt32, 0x7fc0_0041),
                KernelFloatType::Float64 => (MachineIntegerType::UInt64, 0x7ff8_0000_0000_0041),
            };
            let literal = format.written_literal(carrier, bits);
            let words = [exact_first, !exact_first].map(|exact| {
                let point = if exact {
                    point.clone().for_exact_read()
                } else {
                    point.clone().for_indexed_cell_read()
                };
                format.retain(KernelTerm::conditional_raw(
                    KernelType::Program(format.program_type()),
                    [
                        guard.kernel_operand(),
                        KernelTerm::float_read(format, point, source.shared().clone()),
                        literal.clone(),
                    ],
                ))
            });
            let cells = words.each_ref().map(|word| {
                let cell = StoredMemoryValue::from(word.clone());
                let root = cell.0.value.root().expect("retained floating selection");
                assert!(matches!(root.node(), KernelTermNode::If { .. }));
                assert_eq!(cell.identity(), &ProgramStorageKey::native(word));
                assert!(cell.0.word_output.get().is_none());
                let mut locals = crate::kernel::LocalEnvironment::new();
                locals.set("float_choice", word.clone());
                let local = locals.get("float_choice").expect("stored floating local");
                assert_eq!(local.program_type(), format.program_type());
                assert!(local.native_payload().is_none());
                assert!(matches!(
                    local.shared().map(KernelTerm::node),
                    Some(KernelTermNode::If { .. })
                ));
                cell
            });
            // The cell key ignores selection, but the stored producer must
            // preserve it before and after memory interning.
            assert_ne!(cells[0].0.value.root(), cells[1].0.value.root());
            assert!(cells[0] == cells[1]);
            assert_eq!(cells[0].cmp(&cells[1]), std::cmp::Ordering::Equal);
            assert_eq!(hash(&cells[0]), hash(&cells[1]));

            let roots = cells.each_ref().map(|cell| {
                assert!(cell.keeps_written_machine_producer());
                cell.0.value.root().unwrap().clone()
            });
            for (choice, exact) in roots.iter().zip([exact_first, !exact_first]) {
                let KernelTermNode::If { arguments } = choice.node() else {
                    panic!("the floating conditional root");
                };
                assert_eq!(
                    crate::kernel::StoredConditionTerm::from_root(arguments[0].clone()).as_ref(),
                    Some(&guard)
                );
                let KernelTermNode::FloatRead(read) = arguments[1].node() else {
                    panic!("the branch's selected read");
                };
                assert!(!arguments[1].has_cached_machine_leaf());
                let (read_point, address) = read.parts();
                assert_eq!(
                    arguments[1].float_read_parts().unwrap().2,
                    format.load_kind()
                );
                assert_eq!(read_point.is_exact_read(), exact);
                assert_eq!(address.written(), Ok(&source));
                assert_eq!(
                    FloatOperandView::Shared(&arguments[2]).literal(),
                    Some((carrier, bits))
                );
            }
            // Enclosing arithmetic shares the same storage key contract.
            // Check exactly which producer survives interning, even when
            // its selected read is below a unary or a binary operation.
            let negated = roots
                .each_ref()
                .map(|root| KernelTerm::float_negate(format, root.clone()).unwrap());
            let sums = roots.each_ref().map(|root| {
                KernelTerm::float_binary(
                    format,
                    crate::kernel::FloatBinaryOperator::Add,
                    [root.clone(), format.literal_from_bits(1)],
                )
                .unwrap()
            });
            for producers in [roots, negated, sums] {
                let base = SymbolicMemory::new();
                let [first, sibling] = producers.each_ref().map(|root| {
                    base.clone()
                        .store(target.clone(), format.retain(root.clone()))
                });
                assert_eq!(first, sibling);
                let sibling = sibling.store(
                    extra.clone(),
                    crate::kernel::test_terms::int32_literal_value(0),
                );
                for (branch, expected) in [(&sibling, &producers[1]), (&first, &producers[0])] {
                    let point = ProgramPoint::starting_at(branch);
                    let seen_memory = point.seen_memory();
                    let stored = seen_memory
                        .memory()
                        .indexed_stored_value(&target)
                        .expect("stored floating producer");
                    let Some(FloatOperandView::Shared(root)) = FloatOperandView::from_value(stored)
                    else {
                        panic!("the stored floating producer");
                    };
                    assert_eq!(root, expected);
                }
            }
        }
    }
}

fn retained(value: &ProgramValue) -> StoredExecutionValue {
    let root = KernelTermImport::default().argument(&PureFunctionArgument::from(value.clone()));
    ExecutionValue::Shared(root).into()
}

#[test]
fn stored_integer_conversion_keeps_its_operand_destination_and_outer_carrier() {
    let _session = VerificationSession::enter();
    let operand = KernelTerm::variable(KernelType::Integer, Variable(997549));
    let destinations = [MachineIntegerType::Int32, MachineIntegerType::UInt32];
    let [signed, unsigned] = destinations.map(|destination| {
        let producer = KernelTerm::integer_to_machine(destination, operand.clone())
            .unwrap()
            .with_machine_observation_type(MachineIntegerType::UInt64);
        let stored = RetainedProgramValue::from(ExecutionValue::Shared(producer.clone()));
        let root = stored.producer_root().expect("stored typed conversion");
        let KernelTermNode::IntegerToMachine {
            operand: selected,
            destination: written,
        } = root.node()
        else {
            panic!("integer conversion");
        };
        assert_eq!(root.ty(), &KernelType::Program(ProgramType::UInt64));
        assert_eq!(selected.id(), operand.id());
        assert_eq!(*written, destination);
        assert_eq!(
            stored.storage_key(),
            &ProgramStorageKey::Scalar(
                ProgramType::UInt64,
                storage_keys::ScalarStorageKey::integer_conversion(
                    &SharedIntegerTerm::from_root(operand.clone()),
                    destination
                )
            )
        );
        assert!(stored.0.word_output.get().is_none());
        assert_eq!(root, producer);
        assert!(crate::kernel::RetainedUInt64::from_exact_root(&root).is_none());
        assert!(!root.has_cached_machine_leaf());
        stored
    });
    assert_ne!(signed.storage_key(), unsigned.storage_key());
}

#[test]
fn stored_read_views_borrow_their_own_selected_point_without_boxing_a_word() {
    use crate::kernel::StoredMachineTerm;

    for exact_first in [false, true] {
        let _session = VerificationSession::enter();
        let point = ExecutionState::new()
            .begin_function_entry_memory()
            .program_point();
        let address = Address::symbolic(Variable(997_573));
        let points = [exact_first, !exact_first].map(|exact| {
            if exact {
                point.clone().for_exact_read()
            } else {
                point.clone().for_indexed_cell_read()
            }
        });
        let format = MachineIntegerType::Int32;
        let stored = points.each_ref().map(|point| {
            StoredMachineTerm::from_written_read(
                format,
                crate::kernel::KernelMemoryRead::at(point.clone(), &address)
                    .written_read(LoadKind::Int32),
            )
        });
        assert_eq!(stored[0].storage_key(), stored[1].storage_key());
        assert_eq!(hash(stored[0].storage_key()), hash(stored[1].storage_key()));
        for (word, expected) in stored.iter().zip(&points).rev() {
            let MachineOperandView::Shared(root) = word.operand_view();
            let (point, cell, kind) = MachineOperandView::Shared(root).read_point().unwrap();
            assert!(point.written_read_key() == expected.written_read_key());
            assert_eq!(cell, &address);
            assert_eq!(kind, LoadKind::Int32);
            assert_eq!(word.producer_root().as_ref(), Some(root));
            assert!(!word.has_written_output());
        }
    }
}

fn selected_uint64_read(point: ProgramPoint, address: &Address) -> ProgramValue {
    let read = WrittenMachineRead::named(point, Box::new(address.clone()), LoadKind::Bits64);
    ProgramValue::UInt64(RetainedUInt64::from_read(read).expect("a wide read"))
}

#[test]
fn complete_pointer_words_keep_the_selected_numeric_read_and_native_hash() {
    for exact_first in [false, true] {
        let _session = VerificationSession::enter();
        let point = ExecutionState::new()
            .begin_function_entry_memory()
            .program_point();
        let source = Address::symbolic(Variable(997569));
        let identity = Address::symbolic(Variable(997570));
        let target = Address::symbolic(Variable(997571));
        let words = [exact_first, !exact_first].map(|exact| {
            let point = if exact {
                point.clone().for_exact_read()
            } else {
                point.clone().for_indexed_cell_read()
            };
            selected_uint64_read(point, &source).complete_word(identity.clone())
        });
        let cells = words.each_ref().map(|word| {
            let cell = StoredMemoryValue::from(word.clone());
            assert_eq!(cell.identity(), &ProgramStorageKey::native(word));
            assert_eq!(hash(&cell), hash(word));
            let mut locals = crate::kernel::LocalEnvironment::new();
            locals.set("pointer_word", word.clone());
            let local = locals.get("pointer_word").expect("selected local");
            assert!(local.matches_native(word));
            let StoredProgramPayload::PointerInteger { output, .. } = &local.0.value else {
                panic!("retained complete local word");
            };
            assert!(output.get().is_none());
            assert_eq!(local.native_payload(), Some(word));
            let application = SharedPureApplication::intern_fixture(
                "complete_pointer_argument".into(),
                vec![PureFunctionArgument::from(word.clone())],
            );
            let argument = application
                .written_scalar_argument(0)
                .expect("complete argument");
            assert_eq!(argument.storage_key(), cell.identity());
            assert!(application.written_machine_argument(0).is_none());
            let crate::kernel::program_argument!(written) = application.argument(0) else {
                panic!("complete written argument");
            };
            let (ProgramValue::UInt64(selected), ProgramValue::UInt64(original)) =
                (written.numeric_value(), word.numeric_value())
            else {
                panic!("numeric argument read");
            };
            let (selected, _, _) = selected
                .written_read()
                .expect("selected read")
                .written_read_parts();
            let (original, _, _) = original
                .written_read()
                .expect("original read")
                .written_read_parts();
            assert!(selected.written_read_key() == original.written_read_key());
            let StoredProgramPayload::PointerInteger { output, .. } = &cell.0.value else {
                panic!("retained complete word");
            };
            assert!(output.get().is_none());
            cell
        });
        assert_eq!(cells[0], cells[1]);
        assert!(cells[0].cmp(&cells[1]).is_eq());
        let other = words[0]
            .numeric_value()
            .clone()
            .complete_word(source.clone());
        assert_ne!(cells[0], StoredMemoryValue::from(other));

        let base = SymbolicMemory::new();
        let [first, second] = words.map(|word| base.clone().store(target.clone(), word));
        assert_eq!(first, second);
        let second = second.store(source, ProgramValue::uint64_literal(0));
        for (branch, exact) in [(&second, !exact_first), (&first, exact_first)] {
            let point = ProgramPoint::starting_at(branch);
            let seen_memory = point.seen_memory();
            let Some(value @ ProgramValue::PointerInteger(_)) =
                seen_memory.memory().indexed_stored_value(&target)
            else {
                panic!("stored complete pointer word");
            };
            let ProgramValue::UInt64(word) = value.numeric_value() else {
                panic!("selected numeric word");
            };
            let (selected, _, kind) = word
                .written_read()
                .expect("selected read")
                .written_read_parts();
            assert_eq!(kind, LoadKind::Bits64);
            assert_eq!(selected.is_exact_read(), exact);
        }
    }
}

fn complement_of_read(point: ProgramPoint, cell: &Address) -> KernelTerm {
    KernelTerm::machine_unary_shared(
        MachineIntegerType::Int32,
        MachineUnaryOp::BitwiseNot,
        int32_read(point, cell.clone()),
    )
}

#[test]
fn compound_machine_descriptors_keep_each_written_read() {
    for exact_first in [false, true] {
        let _session = VerificationSession::enter();
        let point = ExecutionState::new()
            .begin_function_entry_memory()
            .program_point();
        let source = Address::symbolic(Variable(997584));
        let exports = KernelTermExport::machine_export_count();
        let terms = [exact_first, !exact_first].map(|exact| {
            let point = if exact {
                point.clone().for_exact_read()
            } else {
                point.clone().for_indexed_cell_read()
            };
            stored(complement_of_read(point, &source))
        });
        assert_eq!(terms[0], terms[1]);
        assert!(terms[0].cmp(&terms[1]).is_eq());
        assert_eq!(hash(&terms[0]), hash(&terms[1]));
        for (term, exact) in [(&terms[1], !exact_first), (&terms[0], exact_first)] {
            let (format, op, operand) = term.operand_view().unary().expect("written complement");
            assert_eq!(
                (format, op),
                (MachineIntegerType::Int32, MachineUnaryOp::BitwiseNot)
            );
            let (point, cell, kind) = operand.written_read_point().expect("selected read");
            assert_eq!(point.is_exact_read(), exact);
            assert_eq!((cell, kind), (source.clone(), LoadKind::Int32));
            assert!(!term.has_written_output());
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[test]
fn compound_memory_words_keep_the_written_read_with_cold_keys() {
    for exact_first in [false, true] {
        let _session = VerificationSession::enter();
        let point = ExecutionState::new()
            .begin_function_entry_memory()
            .program_point();
        let address = Address::symbolic(Variable(997560));
        let words = [exact_first, !exact_first].map(|exact| {
            let point = if exact {
                point.clone().for_exact_read()
            } else {
                point.clone().for_indexed_cell_read()
            };
            int32_value(complement_of_read(point, &address))
        });
        let cells = words.each_ref().map(|word| {
            let key = ProgramStorageKey::native(word);
            let cell = StoredMemoryValue::from(word.clone());
            assert_eq!(cell.identity(), &key);
            cell
        });
        assert_eq!(cells[0], cells[1]);
        assert_eq!(cells[0].cmp(&cells[1]), std::cmp::Ordering::Equal);
        assert_eq!(hash(&cells[0]), hash(&cells[1]));
        for (cell, exact) in [(&cells[1], !exact_first), (&cells[0], exact_first)] {
            let StoredProgramPayload::Value(ExecutionValue::Shared(root)) = &cell.0.value else {
                panic!("retained unary producer");
            };
            let KernelTermNode::MachineUnary { operand, .. } = root.node() else {
                panic!("written complement");
            };
            assert!(!root.has_cached_native_argument());
            assert!(!operand.has_cached_native_argument());
            let ProgramValue::Int32(word) = cell.native() else {
                panic!("written complement");
            };
            let (_, op, child) = word.operand_view().unary().expect("written complement");
            assert_eq!(op, MachineUnaryOp::BitwiseNot);
            let Some((point, _, _)) = child.written_read_parts() else {
                panic!("written read");
            };
            assert_eq!(point.is_exact_read(), exact);
        }

        let target = Address::symbolic(Variable(997562));
        let unrelated = Address::symbolic(Variable(997563));
        let base = SymbolicMemory::new();
        let [first, second] = words.map(|word| base.clone().store(target.clone(), word));
        assert_eq!(first, second);
        let second = second.store(unrelated, uint32_value(uint32_literal(1)));
        for (branch, exact) in [(&second, !exact_first), (&first, exact_first)] {
            let point = ProgramPoint::starting_at(branch);
            let seen_memory = point.seen_memory();
            let Some(ProgramValue::Int32(word)) =
                seen_memory.memory().indexed_stored_value(&target)
            else {
                panic!("written branch complement");
            };
            let (_, op, child) = word
                .operand_view()
                .unary()
                .expect("written branch complement");
            assert_eq!(op, MachineUnaryOp::BitwiseNot);
            let Some((selected, _, _)) = child.written_read_parts() else {
                panic!("branch's written read");
            };
            assert_eq!(selected.is_exact_read(), exact);
        }
    }
}

#[test]
fn stored_binary_values_keep_the_operation_format_and_the_written_bits_of_each_leaf() {
    let _session = VerificationSession::enter();
    let literal = machine_literal(MachineIntegerType::UInt8, 0x101);
    let variable = int32_var(Variable(997551));
    let operator = MachineBinaryOp::Subtract;
    let format = MachineIntegerType::Int32;
    let carrier = MachineIntegerType::UInt32;
    for operands in [[literal.clone(), variable.clone()], [variable, literal]] {
        let mut legacy_hash = std::hash::DefaultHasher::new();
        isize::from(storage_keys::scalar_carrier_rank(ProgramType::UInt32)).hash(&mut legacy_hash);
        storage_keys::ScalarStorageKey::hash_written_binary(
            operator,
            format,
            operands
                .each_ref()
                .map(|operand| MachineOperandView::Shared(operand).written_leaf().unwrap()),
            &mut legacy_hash,
        );
        let original = machine_value(
            carrier,
            KernelTerm::machine_binary_shared_as(carrier, format, operator, operands),
        );
        let stored = RetainedProgramValue::from(original.clone());
        let root = stored.root().expect("stored binary root");
        let (format, operator, _) = MachineOperandView::Shared(root)
            .binary()
            .expect("stored binary");
        assert_eq!(format, MachineIntegerType::Int32);
        assert_eq!(operator, crate::kernel::MachineBinaryOp::Subtract);
        let exports = KernelTermExport::machine_export_count();
        assert_eq!(stored.storage_key(), &ProgramStorageKey::native(&original));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        let cell = StoredMemoryValue::from(original.clone());
        assert_eq!(hash(&cell), legacy_hash.finish());
        assert_eq!(hash(&cell), hash(&original));
        assert!(cell.0.word_output.get().is_none());
        assert!(stored.0.word_output.get().is_none());
        assert_eq!(stored.old_form(), &original);
    }
}

fn memory_matrix(values: &[ProgramValue]) {
    let native: Vec<_> = values
        .iter()
        .cloned()
        .map(StoredMemoryValue::from)
        .collect();
    let shared: Vec<_> = values
        .iter()
        .map(|value| {
            let root = match value {
                ProgramValue::Parameter(value) => KernelTermImport::default().algebraic(value),
                ProgramValue::Pointer(value) => {
                    KernelTerm::shared_pointer_value(value.shared().clone())
                }
                _ => {
                    KernelTermImport::default().argument(&PureFunctionArgument::from(value.clone()))
                }
            };
            StoredMemoryValue::from(ExecutionValue::Shared(root))
        })
        .collect();
    for i in 0..values.len() {
        assert_eq!(hash(&native[i]), hash(&shared[i]));
        for j in 0..values.len() {
            let order = values[i].cmp(&values[j]);
            for left in [&native[i], &shared[i]] {
                for right in [&native[j], &shared[j]] {
                    assert_eq!(left.cmp(right), order, "memory {i}/{j}");
                    assert_eq!(left == right, order.is_eq());
                    if left == right {
                        assert_eq!(hash(left), hash(right));
                    }
                }
            }
            assert_eq!(shared[i] == values[j], order.is_eq());
            assert_eq!(values[j] == shared[i], order.is_eq());
        }
    }
}

#[test]
fn descriptor_leaf_keys_do_not_materialize_written_outputs() {
    fn assert_retained_output_cold(
        payload: &StoredProgramPayload,
        word_output: &std::sync::OnceLock<Box<ProgramValue>>,
    ) {
        let StoredProgramPayload::Value(ExecutionValue::Native(ProgramValue::UInt64(word))) =
            payload
        else {
            panic!("expected the retained UInt64 payload");
        };
        assert!(word_output.get().is_none());
        assert!(!word.operand_root().has_cached_native_argument());
    }

    let _session = VerificationSession::enter();
    let format = MachineIntegerType::UInt64;
    let literal = crate::kernel::MachineIntegerConstant::from_bits(format.format(), 19).unwrap();
    for (word, expected) in [
        (int32_literal(19), None),
        (uint64_literal(19), Some(literal)),
        (int32_var(Variable(998845)), None),
    ] {
        let native = ProgramValue::UInt64(retained_uint64(word.clone()));
        let stored = RetainedProgramValue::from(native.clone());
        let root = word.with_machine_observation_type(format);
        let typed = RetainedProgramValue::from(ExecutionValue::Shared(root));
        assert_eq!(stored, typed);
        assert_eq!(
            stored.storage_key().cmp(typed.storage_key()),
            std::cmp::Ordering::Equal
        );
        assert_eq!(hash(stored.storage_key()), hash(typed.storage_key()));
        let source = crate::kernel::StoredProgramValue::from(stored.clone());
        assert_eq!(source.producer_root().as_ref(), typed.root());
        let exports = KernelTermExport::machine_export_count();
        assert_eq!(source.machine_literal(), expected);
        let paths = crate::kernel::eval::evaluate_expression_value_paths(
            &ExecutionState::new(),
            &ProgramExpression::Value(source),
            &PureFactContext::new(),
            &mut ExecutionBudget::new(),
        )
        .unwrap();
        assert!(
            matches!(&paths[0].outcome, ExpressionOutcome::Value(value) if value.shared() == typed.root())
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_retained_output_cold(&stored.0.value, &stored.0.word_output);
        let cell = StoredMemoryValue::from(native.clone());
        let shared_cell = StoredMemoryValue::from(typed.value().clone());
        assert_eq!(hash(&cell), hash(&native));
        assert_eq!(hash(&cell), hash(&shared_cell));
        assert_eq!(cell.cmp(&shared_cell), std::cmp::Ordering::Equal);
        assert_eq!(cell, native);
        assert_retained_output_cold(&cell.0.value, &cell.0.word_output);
        assert_eq!(cell.native(), &native);
        assert_retained_output_cold(&cell.0.value, &cell.0.word_output);
        assert_eq!(stored.old_form(), &native);
        assert_retained_output_cold(&stored.0.value, &stored.0.word_output);
    }
}

#[test]
fn scalar_atom_keys_find_native_and_typed_entries_in_either_direction() {
    use std::collections::{BTreeMap, HashMap};
    let _session = VerificationSession::enter();
    let format = MachineIntegerType::UInt64;
    let exports = KernelTermExport::machine_export_count();
    // Written constructors order literals by spelling and bits, then variables,
    // reads, thread handles and finally the count of an application.
    let mut roots = vec![
        int32_literal(7).with_machine_observation_type(format),
        uint32_literal(7).with_machine_observation_type(format),
        int64_literal(-1).with_machine_observation_type(format),
        uint64_literal(7),
        uint64_literal(8),
        uint64_literal(u64::MAX),
        uint64_var(Variable(998801)),
        uint64_var(Variable(998802)),
    ];
    let point = ProgramPoint::at(&intern_memory(SymbolicMemory::new()));
    let mut reads = [998803, 998804].map(|variable| {
        crate::kernel::KernelMemoryRead::at(point.clone(), &Address::symbolic(Variable(variable)))
            .written_read(LoadKind::Bits64)
    });
    reads.sort_by_key(|read| read.identity());
    roots.extend(reads.map(|read| KernelTerm::from_owned_machine_read(format, read)));
    roots.extend([
        KernelTerm::thread_handle(ThreadHandleId(7)),
        KernelTerm::thread_handle(ThreadHandleId(8)),
        KernelTerm::application_count(&SharedPureApplication::intern_fixture(
            "bytes_of".into(),
            vec![PureFunctionArgument::from(int32_literal_value(8))],
        )),
    ]);
    for mismatched in [
        machine_literal(MachineIntegerType::UInt128, 1 << 100)
            .with_machine_observation_type(format),
        read_root(
            format,
            point,
            Address::symbolic(Variable(998803)),
            LoadKind::Int32,
        ),
    ] {
        assert_eq!(mismatched.ty(), &KernelType::Program(ProgramType::UInt64));
        assert!(crate::kernel::RetainedUInt64::from_exact_root(&mismatched).is_none());
    }
    let values = roots.iter().cloned().map(uint64_value).collect::<Vec<_>>();
    let native = values
        .iter()
        .cloned()
        .map(StoredMemoryValue::from)
        .collect::<Vec<_>>();
    let typed = roots
        .into_iter()
        .map(|root| StoredMemoryValue::from(ExecutionValue::Shared(root)))
        .collect::<Vec<_>>();
    for (insert, lookup) in [(&native, &typed), (&typed, &native)] {
        let ordered = insert.iter().cloned().zip(0..).collect::<BTreeMap<_, _>>();
        let hashed = insert.iter().cloned().zip(0..).collect::<HashMap<_, _>>();
        for (i, key) in lookup.iter().enumerate() {
            assert_eq!(ordered.get(key), Some(&i));
            assert_eq!(hashed.get(key), Some(&i));
            assert_eq!(hash(key), hash(&values[i]));
            for (j, other) in insert.iter().enumerate() {
                assert_eq!(key.cmp(other), i.cmp(&j), "atom indices {i} and {j}");
            }
        }
    }
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

#[test]
fn selecting_a_shared_read_key_leaves_the_exact_read_output_cold() {
    let _session = VerificationSession::enter();
    let point = ExecutionState::new()
        .begin_function_entry_memory()
        .program_point();
    let address = Address::symbolic(Variable(998893));
    for kind in [LoadKind::Int32, LoadKind::UInt32, LoadKind::Bits64] {
        let exact = crate::kernel::KernelMemoryRead::at(point.clone().for_exact_read(), &address)
            .written_read(kind);
        let root = KernelTerm::shared_scalar_read_descriptor(
            MachineIntegerType::UInt64,
            &point.clone().for_indexed_cell_read(),
            address.shared(),
            kind,
        );
        assert!(!root.has_cached_machine_leaf());
        let key = root.scalar_storage_key();
        let (load, written_kind) = exact.identity();
        let supplied = storage_keys::ScalarStorageKey::from_atom(storage_keys::ScalarAtom::Read(
            load,
            written_kind,
        ));
        assert!(key.matches_written_read(&exact));
        assert_eq!(key.cmp(&supplied), std::cmp::Ordering::Equal);
        assert_eq!(hash(&key), hash(&supplied));
        assert!(!root.has_cached_machine_leaf());
    }
}

#[test]
fn hashing_an_integer_address_keeps_each_cells_declaration_cold() {
    use crate::kernel::effective_type::{CAccessClass, CScalarClass};
    for classes in [
        [CScalarClass::Char, CScalarClass::Int],
        [CScalarClass::Int, CScalarClass::Char],
    ] {
        let _session = VerificationSession::enter();
        let address = Address::symbolic(Variable(998897));
        let exports = KernelTermExport::machine_export_count();
        let cells = classes.map(|class| {
            StoredMemoryValue::from(uint64_value(numeric_address(
                &address,
                AddressObjectClass::new(Some(CAccessClass::Scalar(class))),
            )))
        });
        assert_eq!(cells[0], cells[1]);
        assert_eq!(hash(&cells[0]), hash(&cells[1]));
        for (cell, class) in cells.iter().zip(classes) {
            let StoredProgramPayload::Value(ExecutionValue::Native(ProgramValue::UInt64(word))) =
                &cell.0.value
            else {
                panic!("stored address");
            };
            assert!(cell.0.word_output.get().is_none());
            assert!(!word.operand_root().has_cached_native_argument());
            let ProgramValue::UInt64(exposed) = cell.native() else {
                panic!("written word");
            };
            assert_eq!(exposed.operand_root(), word.operand_root());
            let KernelTermNode::IntegerAddress {
                address: selected,
                object_class,
                ..
            } = exposed.operand_root().node()
            else {
                panic!("written address");
            };
            assert!(selected.same_written_producer(address.shared()));
            assert_eq!(*object_class, Some(CAccessClass::Scalar(class)));
            assert!(cell.0.word_output.get().is_none());
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[test]
fn equal_stored_choices_keep_the_written_declaration_of_each_selected_arm() {
    use crate::kernel::effective_type::{CAccessClass, CScalarClass};
    for classes in [
        [CScalarClass::Int, CScalarClass::Char],
        [CScalarClass::Char, CScalarClass::Int],
    ] {
        let _session = VerificationSession::enter();
        let address = Address::symbolic(Variable(998951));
        let exports = KernelTermExport::machine_export_count();
        let branch = |class| {
            numeric_address(
                &address,
                AddressObjectClass::new(Some(CAccessClass::Scalar(class))),
            )
        };
        let condition = StoredConditionTerm::variable(Variable(998952));
        let selections = [classes, [classes[1], classes[0]]];
        let inputs = selections.map(|[yes, no]| machine_if(&condition, branch(yes), branch(no)));
        let choices = inputs.clone().map(stored);
        assert_eq!(choices[0].storage_key(), choices[1].storage_key());
        assert_eq!(hash(&choices[0]), hash(&choices[1]));
        assert!(choices[0].cmp(&choices[1]).is_eq());
        for i in [1, 0] {
            let root = choices[i].root().expect("stored choice");
            let KernelTermNode::If {
                arguments: [guard, yes, no],
            } = root.node()
            else {
                panic!("written choice");
            };
            assert_eq!(guard, &condition.kernel_operand());
            let native = uint64_value(inputs[i].clone());
            assert_eq!(
                ProgramStorageKey::native(&native),
                ProgramStorageKey::Scalar(ProgramType::UInt64, choices[i].storage_key().clone())
            );
            for (word, class) in [yes, no].into_iter().zip(selections[i]) {
                let KernelTermNode::IntegerAddress {
                    address: selected,
                    object_class,
                    ..
                } = word.node()
                else {
                    panic!("written address");
                };
                assert!(selected.same_written_producer(address.shared()));
                assert_eq!(*object_class, Some(CAccessClass::Scalar(class)));
            }
            assert!(!choices[i].has_written_output());
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[test]
fn equal_match_keys_recover_each_arms_written_binding_name() {
    for names in [["field", "value"], ["value", "field"]] {
        let _session = VerificationSession::enter();
        let exports = KernelTermExport::machine_export_count();
        let scrutinee = KernelTermImport::default().algebraic(&KernelMatch::test_scrutinee(vec![
            AlgebraicValueType::Integer,
        ]));
        let binding = KernelTerm::variable(KernelType::Integer, Variable(998939));
        let body = uint32_var(Variable(998940));
        let make = |name: &str| {
            let root = KernelMatch::test_arm(
                scrutinee.clone(),
                vec![binding.clone()],
                BindingNames::written(&[name.to_owned()]),
                body.clone(),
            )
            .into_term();
            ProgramValue::UInt32(RetainedUInt32::from_match_root(root).unwrap())
        };
        let address = Address::symbolic(Variable(998941));
        let base = SymbolicMemory::new();
        let [first, second] = names.map(|name| base.clone().store(address.clone(), make(name)));
        assert_eq!(first, second);
        assert!(base.known_value(&address).is_none());
        let expected_key = ProgramStorageKey::native(&make(names[0]));
        let other_address = Address::symbolic(Variable(998950));
        let second = second.store(other_address, uint32_value(uint32_literal(8)));
        for (branch, name) in [(&second, names[1]), (&first, names[0])] {
            let point = ProgramPoint::starting_at(branch);
            let value = point
                .seen_memory()
                .memory()
                .known_retained_value(&address)
                .expect("stored match");
            let root = value.shared().expect("retained match");
            let KernelTermNode::Match(matched) = root.node() else {
                panic!("retained match");
            };
            assert_eq!(matched.arms[0].binding_names.get(0), Some(name));
            assert_eq!(ProgramStorageKey::shared(root), expected_key);
            let seen_memory = point.seen_memory();
            let Some(ProgramValue::UInt32(word)) =
                seen_memory.memory().indexed_stored_value(&address)
            else {
                panic!("written match");
            };
            let KernelTermNode::Match(written) = word.operand_root().node() else {
                panic!("written match");
            };
            assert_eq!(written.arguments, [scrutinee.clone(), body.clone()]);
            assert_eq!(written.arms[0].variant, "Arm");
            assert_eq!(written.arms[0].bindings, std::slice::from_ref(&binding));
            assert_eq!(written.arms[0].binding_names.get(0), Some(name));
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[test]
fn stored_range_folds_keep_each_bounds_read_point_and_body_declaration() {
    use crate::kernel::effective_type::{CAccessClass, CScalarClass};
    for first_exact in [false, true] {
        let _session = VerificationSession::enter();
        let point = ExecutionState::new()
            .begin_function_entry_memory()
            .program_point();
        let address = Address::symbolic(Variable(998936));
        let accumulator = Variable(998937);
        let item = Variable(998938);
        let exports = KernelTermExport::machine_export_count();
        let make = |exact| {
            let (selected, class) = if exact {
                (point.clone().for_exact_read(), CScalarClass::Int)
            } else {
                (point.clone().for_indexed_cell_read(), CScalarClass::Char)
            };
            int32_range_fold(
                accumulator,
                item,
                [
                    read_word(selected, address.clone(), LoadKind::Int32),
                    int32_var(item),
                    int32_literal(0),
                    numeric_address(
                        &address,
                        AddressObjectClass::new(Some(CAccessClass::Scalar(class))),
                    ),
                ],
            )
        };
        let [first, second] = [first_exact, !first_exact].map(|exact| {
            stored(make(exact).with_machine_observation_type(MachineIntegerType::UInt64))
        });
        assert_eq!(first, second);
        assert_eq!(hash(&first), hash(&second));
        for (term, exact) in [(&second, !first_exact), (&first, first_exact)] {
            let root = term.root().expect("retained fold");
            let KernelTermNode::Fold(fold) = root.node() else {
                panic!("written fold")
            };
            assert_eq!(term.format(), MachineIntegerType::UInt64);
            assert_eq!(term.storage_key(), &make(exact).scalar_storage_key());
            assert_eq!((fold.accumulator, fold.item), (accumulator, item));
            let [start, end, initial, body] = &fold.arguments;
            assert_eq!(end, &int32_var(item));
            assert_eq!(initial, &int32_literal(0));
            let (selected, cell, kind) = MachineOperandView::Shared(start)
                .written_read_point()
                .expect("bound read");
            assert_eq!(selected.is_exact_read(), exact);
            assert_eq!((cell, kind), (address.clone(), LoadKind::Int32));
            let KernelTermNode::IntegerAddress {
                address: source,
                object_class,
                ..
            } = body.node()
            else {
                panic!("body address")
            };
            assert!(source.same_written_producer(address.shared()));
            assert_eq!(
                *object_class,
                Some(CAccessClass::Scalar(if exact {
                    CScalarClass::Int
                } else {
                    CScalarClass::Char
                }))
            );
            assert!(!term.has_written_output());
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[test]
fn equal_memory_keys_keep_each_branch_read_and_address_declaration() {
    use crate::kernel::effective_type::{CAccessClass, CScalarClass};

    for exact_first in [false, true] {
        let _session = VerificationSession::enter();
        let point = ExecutionState::new()
            .begin_function_entry_memory()
            .program_point();
        let read_address = Address::symbolic(Variable(998956));
        let address_cell = Address::symbolic(Variable(998957));
        let read_cell = Address::symbolic(Variable(998958));
        let unrelated_cell = Address::symbolic(Variable(998959));
        let class = |exact| {
            CAccessClass::Scalar(if exact {
                CScalarClass::Int
            } else {
                CScalarClass::Char
            })
        };
        let exports = KernelTermExport::machine_export_count();
        let base = SymbolicMemory::new();
        let [first, second] = [exact_first, !exact_first].map(|exact| {
            let selected = if exact {
                point.clone().for_exact_read()
            } else {
                point.clone().for_indexed_cell_read()
            };
            base.clone()
                .store(
                    read_cell.clone(),
                    selected_uint64_read(selected, &read_address),
                )
                .store(
                    address_cell.clone(),
                    uint64_value(numeric_address(
                        &read_address,
                        AddressObjectClass::new(Some(class(exact))),
                    )),
                )
        });
        assert_eq!(first, second);
        let second = second.store(unrelated_cell.clone(), uint32_value(uint32_literal(1)));
        for (branch, exact) in [(&second, !exact_first), (&first, exact_first)] {
            let point = ProgramPoint::starting_at(branch);
            let seen_memory = point.seen_memory();
            let Some(ProgramValue::UInt64(word)) =
                seen_memory.memory().indexed_stored_value(&read_cell)
            else {
                panic!("written word");
            };
            let (producer, _, _) = word
                .written_read()
                .expect("written read")
                .written_read_parts();
            assert_eq!(producer.is_exact_read(), exact);
            let seen_memory = point.seen_memory();
            let Some(ProgramValue::UInt64(word)) =
                seen_memory.memory().indexed_stored_value(&address_cell)
            else {
                panic!("written word");
            };
            let KernelTermNode::IntegerAddress {
                address: selected,
                object_class,
                ..
            } = word.operand_root().node()
            else {
                panic!("written address");
            };
            assert!(selected.same_written_producer(read_address.shared()));
            assert_eq!(*object_class, Some(class(exact)));
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(first.known_value(&unrelated_cell).is_none());
    }
}

#[test]
fn storing_imported_exact_reads_reuses_the_selected_load_without_export() {
    use crate::kernel::eval::{
        capture_load_variable_registry, read_observation_at, restore_load_variable_registry,
        select_exact_scalar_cell,
    };

    let _session = VerificationSession::enter();
    let state = ExecutionState::new().begin_function_entry_memory();
    let point = state.program_point().for_exact_read();
    let source = Address::symbolic(Variable(998911));
    let destination = Address::symbolic(Variable(998912));
    let kind = LoadKind::Bits64;
    let empty = capture_load_variable_registry();
    let empty_loads = crate::kernel::interned_load_contents();
    let first = select_exact_scalar_cell(&point, &source, kind, 8).written_read(kind);
    let second = select_exact_scalar_cell(&point, &destination, kind, 8).written_read(kind);
    let registered = capture_load_variable_registry();
    let registered_loads = crate::kernel::interned_load_contents();
    assert_ne!(registered_loads, empty_loads);

    let expected_first = StoredMemoryValue::from(ProgramValue::UInt64(
        crate::kernel::RetainedUInt64::from_read(first.clone()).unwrap(),
    ));
    let expected_second = StoredMemoryValue::from(ProgramValue::UInt64(
        crate::kernel::RetainedUInt64::from_read(second).unwrap(),
    ));
    let root = KernelTerm::owned_imported_scalar(
        ProgramType::UInt64,
        WrittenWordSlot::Read(first, Default::default()),
    );
    let KernelTermNode::ImportedScalar(input) = root.node() else {
        panic!("exact imported read");
    };
    let (_, original) = input.exact_machine_read().expect("written read descriptor");
    let exports = KernelTermExport::machine_export_count();
    let read = input.machine_value().expect("registered 64-bit read");
    let (_, operand) = read.written_integer_operand().unwrap();
    assert_eq!(
        operand
            .held_read_identity()
            .as_ref()
            .map(|(load, kind)| (load, *kind)),
        Some(original.borrowed_identity())
    );
    assert!(
        ExecutionValue::Shared(root.clone())
            .program_truth_claim()
            .is_ok()
    );
    assert!(!input.has_cached_exact_read_argument() && !root.has_exported_machine_leaf());
    assert!(!root.has_cached_native_argument());
    for (registry, loads, has_observation) in [
        (&empty, &empty_loads, false),
        (&registered, &registered_loads, true),
    ] {
        restore_load_variable_registry(registry);
        let memory = state
            .memory()
            .clone()
            .store_retained(destination.clone(), root.clone().into());
        let stored = memory
            .cells
            .concrete()
            .get(&destination)
            .expect("stored cell");
        let canonical = crate::kernel::memory_history::canonical_memory_deep(&memory);
        let preserved = canonical
            .cells
            .concrete()
            .get(&destination)
            .expect("canonical stored cell");
        assert!(std::sync::Arc::ptr_eq(&stored.0, &preserved.0));
        let stored = preserved;
        assert!(stored == &expected_first);
        assert_eq!(stored.cmp(&expected_first), std::cmp::Ordering::Equal);
        assert_eq!(
            stored.cmp(&expected_second),
            expected_first.cmp(&expected_second)
        );
        assert_eq!(hash(stored), hash(&expected_first));
        let Some((carrier, read)) = stored.0.value.written_machine_read() else {
            panic!("stored read descriptor");
        };
        assert_eq!(carrier, MachineIntegerType::UInt64);
        assert_eq!(read.identity(), original.identity());
        let (selected, address, actual_kind) = read.written_read_parts();
        assert!(selected.written_read_key() == point.written_read_key());
        assert_eq!((address, actual_kind), (&source, kind));
        assert!(!input.has_cached_exact_read_argument() && !root.has_exported_machine_leaf());
        assert!(!root.has_cached_native_argument());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        // Keying an unregistered read's root interns its load; a registered
        // read reuses the selected one.
        if has_observation {
            assert_eq!(&crate::kernel::interned_load_contents(), loads);
        }
        if has_observation {
            let observation = read_observation_at(read.written_read_parts());
            assert_eq!(observation.bytes, 8);
            assert!(observation.origin.is_some());
        }
    }
}

#[test]
fn indexed_store_version_checks_keep_its_written_read_cold() {
    use crate::kernel::eval::select_exact_scalar_cell;

    let _session = VerificationSession::enter();
    let destination = SymbolicMemory::local_pointer("indexed_store_read");
    let state = ExecutionState::new()
        .with_memory(SymbolicMemory::new().with_block(destination.base.clone(), 8))
        .begin_function_entry_memory();
    let point = state.program_point().for_exact_read();
    let source = Address::symbolic(Variable(997_091));
    let kind = LoadKind::of_type(ProgramType::UInt64).unwrap();
    let word = select_exact_scalar_cell(&point, &source, kind, 8).written_read(kind);
    let root = KernelTerm::owned_imported_scalar(
        ProgramType::UInt64,
        WrittenWordSlot::Read(word, Default::default()),
    );
    let memory = state
        .memory()
        .clone()
        .store_retained(destination.clone(), root.into());
    let after = state.with_memory(memory);
    let stored = after.memory().cells.concrete().get(&destination).unwrap();
    assert!(
        stored.written_machine_read().is_some(),
        "stored written read"
    );

    let point = after.program_point();
    let loads = crate::kernel::interned_load_contents();
    let version = point
        .indexed_integer_version(&destination, kind)
        .expect("defining integer store");
    let detached = ProgramPoint::detached(&version.seen_memory());
    assert!(version.names_detached_store_read(&detached, &destination, kind));
    assert!(!version.names_detached_store_read(&detached, &destination, LoadKind::UInt32));
    assert!(
        point
            .indexed_integer_version(&destination, LoadKind::UInt32)
            .is_none()
    );

    let selected = version.indexed_stored_value_for_cell(&destination).unwrap();
    assert!(std::sync::Arc::ptr_eq(&stored.0, &selected.0));
    assert_eq!(crate::kernel::interned_load_contents(), loads);
}

#[test]
fn canonical_read_chain_keeps_the_stored_exact_uint64_producer_cold() {
    use crate::kernel::eval::{read_observation_at, select_exact_scalar_cell};

    let _session = VerificationSession::enter();
    let destination = SymbolicMemory::local_pointer("canonical_indexed_store");
    let state = ExecutionState::new()
        .with_memory(SymbolicMemory::new().with_block(destination.base.clone(), 8))
        .begin_function_entry_memory();
    let selected = state.program_point().for_exact_read();
    let source = Address::symbolic(Variable(997_110));
    let kind = LoadKind::of_type(ProgramType::UInt64).unwrap();
    let witness = select_exact_scalar_cell(&selected, &source, kind, 8).written_read(kind);
    let root = KernelTerm::owned_imported_scalar(
        ProgramType::UInt64,
        WrittenWordSlot::Read(witness, Default::default()),
    );
    let memory = state
        .memory()
        .clone()
        .store_retained(destination.clone(), root.clone().into());
    let state = state.with_memory(memory);
    let stored = state.memory().cells.concrete().get(&destination).unwrap();
    let Some((carrier, read)) = stored.0.value.written_machine_read() else {
        panic!("owned exact read after #5898");
    };
    assert_eq!(carrier, MachineIntegerType::UInt64);

    // The landed UInt64 admission can own this complete descriptor.
    let held = StoredMachineTerm::from_uint64_read(read.clone().into_owned());
    assert_eq!(held.format(), carrier);
    assert!(!held.has_written_output());
    assert_eq!(read_observation_at(read.written_read_parts()).bytes, 8);

    let indexed = state
        .program_point()
        .indexed_integer_version(&destination, kind)
        .expect("defining indexed store");
    let check_result = |input: &WrittenMachineRead| {
        let result =
            crate::kernel::memory_history::structural_read_value(input).expect("structural read");
        let canonical = result.as_read().expect("selected source read");
        let (point, address, actual_kind) = canonical.written_read_parts();
        assert!(point.written_read_key() == selected.written_read_key());
        assert_eq!((address, actual_kind), (&source, kind));
        assert_eq!(canonical.identity(), read.identity());
        assert_eq!(read_observation_at(canonical.written_read_parts()).bytes, 8);
        assert!(
            stored.0.word_output.get().is_none(),
            "full read canonicalization must leave the source cell's native output cold"
        );
    };
    for point in [indexed, state.program_point().for_exact_read()] {
        let input = crate::kernel::KernelMemoryRead::at(point, &destination).written_read(kind);
        check_result(&input);
        assert!(
            crate::kernel::memory_history::atomic_canonicalization_keeps_owned_read(
                &input, carrier
            )
        );
        check_result(&input);
    }
}

#[test]
fn canonical_slice_count_keeps_its_own_checked_read_after_registry_restore() {
    use crate::kernel::eval::{
        capture_load_variable_registry, observed_scalar_read_width, read_observation_at,
        restore_load_variable_registry, select_exact_scalar_cell,
    };
    use crate::kernel::memory_history::{
        atomic_canonicalization_keeps_owned_read, clear_canonical_form_caches,
        structural_read_value,
    };

    let _session = VerificationSession::enter();
    let empty = capture_load_variable_registry();
    let empty_loads = crate::kernel::interned_load_contents();
    let slice_cell = SymbolicMemory::local_pointer("whole_slice_source");
    let destination = SymbolicMemory::local_pointer("whole_slice_destination");
    let unrelated_cell = SymbolicMemory::local_pointer("thin_pointer_destination");
    let data = Pointer::new(
        Address::symbolic(Variable(997_113)),
        ProgramType::UInt8Pointer,
    );
    let kind = LoadKind::SliceCount;
    let bytes = crate::kernel::WIDE_POINTER_BYTE_WIDTH;
    let state = ExecutionState::new()
        .with_memory(
            SymbolicMemory::new()
                .with_block(destination.base.clone(), bytes)
                .with_block(
                    unrelated_cell.base.clone(),
                    crate::kernel::C_POINTER_BYTE_WIDTH,
                )
                .store(unrelated_cell.clone(), ProgramValue::Pointer(data.clone())),
        )
        .begin_function_entry_memory();
    let point = state.program_point().for_exact_read();
    let source = select_exact_scalar_cell(&point, &slice_cell, kind, bytes).written_read(kind);
    let count = KernelTerm::owned_imported_scalar(
        ProgramType::UInt64,
        WrittenWordSlot::Read(source, Default::default()),
    );
    let KernelTermNode::ImportedScalar(input) = count.node() else {
        panic!("exact imported count");
    };
    let (carrier, source) = input.exact_machine_read().expect("written count read");
    assert_eq!(carrier, MachineIntegerType::UInt64);
    let whole = KernelTerm::shared_pointer_value(data.shared().with_element_count(count.clone()));
    let memory = state
        .memory()
        .clone()
        .store_retained(destination.clone(), whole.clone().into());
    let after = state.with_memory(memory);
    let exact = after.program_point().for_exact_read();
    let read = select_exact_scalar_cell(&exact, &destination, kind, bytes).written_read(kind);
    let thin = select_exact_scalar_cell(&exact, &unrelated_cell, kind, bytes).written_read(kind);
    let scalar = select_exact_scalar_cell(&exact, &destination, LoadKind::Bits64, 8)
        .written_read(LoadKind::Bits64);
    let registered = capture_load_variable_registry();
    let registered_loads = crate::kernel::interned_load_contents();
    assert!(
        !input.has_cached_exact_read_argument() && !count.has_exported_machine_leaf(),
        "the store keeps the count cold"
    );
    let exports = KernelTermExport::machine_export_count();

    for (registry, loads, recorded_width) in [
        (&empty, &empty_loads, None),
        (&registered, &registered_loads, Some(bytes)),
    ] {
        restore_load_variable_registry(registry);
        clear_canonical_form_caches();
        let selected = structural_read_value(&read).expect("structural slice count");
        let selected = selected.as_read().expect("selected stored count");
        let (selected_point, selected_cell, selected_kind) = selected.written_read_parts();
        assert!(selected_point.written_read_key() == point.written_read_key());
        assert_eq!((selected_cell, selected_kind), (&slice_cell, kind));
        assert_eq!(selected.identity(), source.identity());
        assert!(atomic_canonicalization_keeps_owned_read(&read, carrier));
        let observation = read_observation_at(selected.written_read_parts());
        assert_eq!(observation.bytes, bytes);
        assert_eq!(
            observed_scalar_read_width(selected_point, selected_cell, selected_kind),
            recorded_width
        );
        assert!(!input.has_cached_exact_read_argument() && !count.has_exported_machine_leaf());
        assert!(!count.has_cached_native_argument());
        assert!(!whole.has_cached_native_argument());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(&crate::kernel::interned_load_contents(), loads);
    }

    // A scalar read cannot use the slice's count, and a thin cell has none.
    for other in [&scalar, &thin] {
        let unchanged = structural_read_value(other).expect("unresolved read");
        assert_eq!(unchanged.as_read().unwrap().as_ref(), other);
        assert!(!atomic_canonicalization_keeps_owned_read(other, carrier));
    }
}

#[test]
fn exact_written_read_names_only_a_registered_load() {
    let _session = VerificationSession::enter();
    let point = ExecutionState::new()
        .begin_function_entry_memory()
        .program_point()
        .for_exact_read();
    let address = Address::symbolic(Variable(997_114));
    let cell = crate::kernel::KernelMemoryRead::at(point, &address);
    let format = MachineIntegerType::UInt64;
    let kind = LoadKind::Bits64;
    let bare = cell.scalar_operand(format, kind);
    let descriptor = StoredMachineTerm::from_root(bare.clone()).unwrap();
    // No read has registered this cell's load: the descriptor owns no read,
    // and asking creates none.
    let loads = crate::kernel::interned_load_contents();
    assert!(descriptor.exact_written_read().is_none());
    assert_eq!(crate::kernel::interned_load_contents(), loads);
    let held = cell.written_read(kind);
    let owned = StoredMachineTerm::from_uint64_read(held.clone());
    let loads = crate::kernel::interned_load_contents();
    let exports = KernelTermExport::machine_export_count();
    assert!(!bare.has_cached_machine_leaf());
    let (carrier, read) = owned.exact_written_read().expect("held load");
    assert_eq!(carrier, format);
    assert_eq!(read.identity(), held.identity());
    assert!(!owned.has_written_output());
    // Once registered, the descriptor names that same load.
    let (carrier, read) = descriptor.exact_written_read().expect("registered load");
    assert_eq!(carrier, format);
    assert_eq!(read.identity(), held.identity());
    assert_eq!(crate::kernel::interned_load_contents(), loads);
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    let selected = bare.cache_descriptor_read().expect("selected read");
    assert_eq!(selected.identity(), held.identity());
    assert!(bare.has_cached_machine_leaf());
    assert!(!bare.has_exported_machine_leaf());
    assert_eq!(crate::kernel::interned_load_contents(), loads);
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

#[test]
fn union_read_canonicalization_reuses_the_cold_owned_memo_result() {
    for source in [MachineIntegerType::Int64, MachineIntegerType::UInt64] {
        for destination in [ProgramType::Int64, ProgramType::UInt64] {
            check_wide_union_read_canonicalization(source, destination);
        }
    }
}

fn check_wide_union_read_canonicalization(
    source_carrier: MachineIntegerType,
    destination: ProgramType,
) {
    use crate::kernel::eval::{read_observation_at, select_exact_scalar_cell};
    use crate::kernel::memory_history::{
        atomic_canonicalization_keeps_owned_read, atomic_canonicalization_term_visits,
        canonical_memory_deep, reset_atomic_canonicalization_term_visits,
    };

    let _session = VerificationSession::enter();
    let kind = LoadKind::Bits64;
    let source = Address::symbolic(Variable(997_115));
    let intermediate = SymbolicMemory::local_pointer("union_count_source");
    let initial = ExecutionState::new()
        .with_memory(SymbolicMemory::new().with_block(intermediate.base.clone(), 8))
        .begin_function_entry_memory();
    let selected = initial.program_point().for_exact_read();
    let source_word = select_exact_scalar_cell(&selected, &source, kind, 8).written_read(kind);
    let initial_memory = initial.memory().clone().store_retained(
        intermediate.clone(),
        KernelTerm::owned_imported_scalar(
            source_carrier.program_type(),
            WrittenWordSlot::Read(source_word.clone(), Default::default()),
        )
        .into(),
    );
    let state = initial.with_memory(initial_memory);
    let input =
        select_exact_scalar_cell(&state.program_point(), &intermediate, kind, 8).written_read(kind);
    let root = KernelTerm::owned_imported_scalar(
        destination,
        WrittenWordSlot::Read(input, Default::default()),
    );
    let input = root.held_written_machine_read().expect("exact read");
    let make_union = |name, observed| {
        let cell = SymbolicMemory::local_pointer(name);
        let mut memory = SymbolicMemory::new().store_retained_union_views(
            cell.clone(),
            8,
            vec![(cell.clone(), destination, root.clone().into())],
        );
        let key = (cell, destination);
        if observed {
            std::sync::Arc::make_mut(&mut memory.union_cells)
                .insert(key.clone(), StoredMemoryValue::observed(root.clone()));
        }
        (memory, key)
    };
    let first = make_union("union_first", false);
    let second = make_union("union_second", true);
    let exports = KernelTermExport::machine_export_count();
    let loads = crate::kernel::interned_load_contents();
    reset_atomic_canonicalization_term_visits();
    for (index, (memory, key)) in [first, second].into_iter().enumerate() {
        let original = memory.union_cells.get(&key).unwrap();
        let canonical = canonical_memory_deep(&memory);
        let actual = canonical.union_cells.get(&key).unwrap();
        let read = actual.written_machine_read().expect("checked union view");
        let (point, address, read_kind) = read.written_read_parts();
        assert!(point.written_read_key() == selected.written_read_key());
        assert_eq!((address, read_kind), (&source, kind));
        assert_eq!(read.identity(), source_word.identity());
        assert_eq!(read_observation_at(read.written_read_parts()).bytes, 8);
        assert_eq!(actual.program_type(), destination);
        assert_eq!(actual.is_observed(), index == 1);
        let expected = match destination {
            ProgramType::UInt64 => ProgramValue::UInt64(
                crate::kernel::RetainedUInt64::from_read(source_word.clone()).unwrap(),
            ),
            ProgramType::Int64 => ProgramValue::Int64(
                crate::kernel::RetainedInt64::from_read(source_word.clone()).unwrap(),
            ),
            _ => unreachable!("64-bit union view"),
        };
        let expected = if index == 1 {
            StoredMemoryValue::observed(expected)
        } else {
            StoredMemoryValue::from(expected)
        };
        assert_eq!(actual.cmp(&expected), std::cmp::Ordering::Equal);
        assert_eq!(hash(actual), hash(&expected));
        for value in [original, actual] {
            assert!(value.written_machine_read().is_some(), "owned read");
            assert!(value.0.word_output.get().is_none());
        }
        assert!(atomic_canonicalization_keeps_owned_read(
            &input,
            source_carrier
        ));
        assert_eq!(atomic_canonicalization_term_visits(), 1);
    }
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    assert_eq!(crate::kernel::interned_load_contents(), loads);
}

#[test]
fn deep_canonicalization_keeps_distinct_written_reads_of_equal_memories() {
    for exact_first in [false, true] {
        let _session = VerificationSession::enter();
        let state = ExecutionState::new().begin_function_entry_memory();
        let point = state.program_point();
        let source = Address::symbolic(Variable(998913));
        let destination = Address::symbolic(Variable(998914));
        let memories = [exact_first, !exact_first].map(|exact| {
            let point = if exact {
                point.clone().for_exact_read()
            } else {
                point.clone().for_indexed_cell_read()
            };
            state
                .memory()
                .clone()
                .store(destination.clone(), selected_uint64_read(point, &source))
        });
        assert!(memories[0] == memories[1]);
        for (memory, exact) in memories.iter().zip([exact_first, !exact_first]) {
            let canonical = crate::kernel::memory_history::canonical_memory_deep(memory);
            let cell = canonical.cells.concrete().get(&destination).unwrap();
            let original = memory.cells.concrete().get(&destination).unwrap();
            assert!(std::sync::Arc::ptr_eq(&cell.0, &original.0));
            let read = cell.written_machine_read().unwrap();
            let (point, address, kind) = read.written_read_parts();
            assert_eq!(
                (point.is_exact_read(), address, kind),
                (exact, &source, LoadKind::Bits64)
            );
        }
    }
}

#[test]
fn stored_reads_keep_the_selected_point_when_their_keys_agree() {
    for exact_first in [false, true] {
        let _session = VerificationSession::enter();
        let point = ExecutionState::new()
            .begin_function_entry_memory()
            .program_point();
        let address = Address::symbolic(Variable(998894));
        let word = |exact| {
            let selected = if exact {
                point.clone().for_exact_read()
            } else {
                point.clone().for_indexed_cell_read()
            };
            selected_uint64_read(selected, &address)
        };
        let first = StoredMemoryValue::from(word(exact_first));
        let second = StoredMemoryValue::from(word(!exact_first));
        assert_eq!(first, second);
        assert_eq!(hash(&first), hash(&second));
        for (cell, expected) in [(second, !exact_first), (first, exact_first)] {
            assert!(cell.written_machine_read().is_some(), "stored read");
            let source = RetainedProgramValue::from(word(expected));
            let exports = KernelTermExport::machine_export_count();
            let root = source.numeric_value().producer_root().unwrap();
            let (written, source_cell, kind) = MachineOperandView::Shared(&root)
                .written_read_parts()
                .unwrap();
            assert_eq!(
                (written.is_exact_read(), source_cell, kind),
                (expected, &address, LoadKind::Bits64)
            );
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert!(cell.0.word_output.get().is_none());
            let ProgramValue::UInt64(word) = cell.native() else {
                panic!("written word");
            };
            let (selected, cell_address, kind) = word
                .written_read()
                .expect("written read")
                .written_read_parts();
            assert_eq!(kind, LoadKind::Bits64);
            assert_eq!(selected.is_exact_read(), expected);
            assert_eq!(cell_address, &address);
        }
    }
}

#[test]
fn word_call_storage_borrows_unsized_arguments_and_their_exact_read_points() {
    let _session = VerificationSession::enter();
    let variable = Variable(998895);
    let point = ExecutionState::new()
        .begin_function_entry_memory()
        .program_point();
    let address = Address::symbolic(Variable(998896));
    for exact_first in [false, true] {
        let cell = |exact| {
            let selected = if exact {
                point.clone().for_exact_read()
            } else {
                point.clone().for_indexed_cell_read()
            };
            let read = WrittenMachineRead::named(
                selected.clone(),
                Box::new(address.clone()),
                LoadKind::Bits64,
            );
            let load = read.identity().0;
            let slots = [
                WrittenWordSlot::rewritten_argument(int32_var(variable)).unwrap(),
                WrittenWordSlot::Read(read, Default::default()),
            ];
            let ty = MachineIntegerType::UInt8;
            let call = KernelTerm::written_word_call(ty, "word_source".into(), slots);
            (
                StoredMemoryValue::from(machine_value(ty, call)),
                selected,
                load,
            )
        };
        let first = cell(exact_first);
        let second = cell(!exact_first);
        assert_eq!(first.0, second.0);
        let exports = KernelTermExport::machine_export_count();
        for (cell, point, load) in [second, first] {
            let stored = StoredMachineTerm::from_value(cell.into_value()).unwrap();
            let root = stored.root().expect("retained call spelling");
            assert_eq!(root.ty(), &KernelType::Program(ProgramType::UInt8));
            let (name, slots) = stored.operand_view().word_call().unwrap();
            assert_eq!(name, "word_source");
            let (format, first) = slots.argument(0).unwrap();
            assert_eq!(format, None);
            assert_eq!(first.variable(), Some(&variable));
            let Some(WrittenWordSlot::Read(read, output)) = slots.retained_word_slot(1) else {
                panic!("written read argument");
            };
            let (selected, cell, kind) = read.written_read_parts();
            assert_eq!(selected.is_exact_read(), point.is_exact_read());
            assert_eq!(selected.read_version_id(), point.read_version_id());
            assert_eq!(read.borrowed_identity(), (&load, LoadKind::Bits64));
            assert_eq!((cell, kind), (&address, LoadKind::Bits64));
            assert!(output.get().is_none());
            assert!(!stored.has_written_output());
            assert!(slots.get(2).is_none());
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[test]
fn program_bool_storage_keys_use_the_written_call_slots() {
    let _session = VerificationSession::enter();
    let byte = MachineIntegerType::UInt8;
    let slots = [
        int32_var(Variable(998697)),
        crate::kernel::test_terms::machine_literal(byte, 1),
    ]
    .map(|value| crate::kernel::primitives::WrittenWordSlot::rewritten_argument(value).unwrap());
    let call = KernelTerm::written_word_call(byte, "boolean_storage_input".into(), slots);
    let value = ProgramValue::Bool(crate::kernel::RetainedBool::from_test_root(call.clone()));
    let root = KernelTermImport::default().argument(&PureFunctionArgument::from(value.clone()));
    let Some(crate::kernel::program_argument!(ProgramValue::Bool(stored_word))) =
        root.written_argument()
    else {
        panic!("Boolean call descriptor")
    };
    assert_eq!(stored_word.operand_root(), &call);
    assert!(call.node().written_word_slots().is_some());
    assert!(!call.node().written_call_has_native_output());
    assert!(!stored_word.operand_root().has_exported_machine_leaf());

    let stored = StoredExecutionValue::from(ExecutionValue::Shared(root.clone()));
    assert_eq!(stored, StoredExecutionValue::from(value.clone()));
    let cell = StoredMemoryValue::from(ExecutionValue::Shared(root.clone()));
    assert_eq!(cell, StoredMemoryValue::from(value));
    assert!(!call.node().written_call_has_native_output());
    assert!(!stored_word.operand_root().has_exported_machine_leaf());
}

#[test]
fn nonnumeric_storage_keys_preserve_native_pairwise_order_and_hash_classes() {
    let _session = VerificationSession::enter();
    let mut values = vec![ProgramValue::Void];
    use crate::kernel::{RetainedBool, StoredConditionTerm};
    let byte = MachineIntegerType::UInt8;
    let one = crate::kernel::test_terms::machine_literal(byte, 1);
    let mask = crate::kernel::test_terms::binary(
        byte,
        MachineBinaryOp::BitwiseAnd,
        int32_var(Variable(998601)),
        one,
    );
    let handle = KernelTerm::thread_handle(crate::kernel::primitives::ThreadHandleId(998696));
    values.extend([
        ProgramValue::Bool(RetainedBool::from_test_root(
            handle.with_machine_observation_type(byte),
        )),
        ProgramValue::bool_constant(true),
        ProgramValue::Bool(RetainedBool::cast(
            byte,
            &StoredConditionTerm::constant(true),
        )),
        ProgramValue::Bool(RetainedBool::from_test_root(mask)),
        crate::kernel::test_terms::bool_literal_value(byte, 2),
        ProgramValue::Bool(RetainedBool::byte_variable(Variable(998601))),
        ProgramValue::bool_variable(Variable(998602)),
    ]);
    for bits in [0, 0x80000000, 0x7fc00001, 0x7fc00002] {
        values.push(crate::kernel::float32(
            crate::kernel::FloatWord::uint32_bits(bits),
        ));
    }
    for bits in [0, 0x8000000000000000, 0x7ff8000000000001] {
        values.push(crate::kernel::float64(
            crate::kernel::FloatWord::uint64_bits(bits),
        ));
    }
    values.push(ProgramValue::Pointer(Pointer::new(
        Address::symbolic(Variable(998603)),
        ProgramType::Int32Pointer,
    )));
    for left in &values {
        for right in &values {
            let expected = left.cmp(right);
            for a in [StoredExecutionValue::from(left.clone()), retained(left)] {
                for b in [StoredExecutionValue::from(right.clone()), retained(right)] {
                    assert_eq!(a.cmp(&b), expected, "{left:?} vs {right:?}");
                    assert_eq!(a == b, left == right);
                    if a == b {
                        assert_eq!(hash(&a), hash(&b));
                    }
                }
            }
            let a = StoredMemoryValue::from(left.clone());
            let b = StoredMemoryValue::from(right.clone());
            assert_eq!(a.cmp(&b), expected);
            let shared = StoredMemoryValue::from(retained(left).into_value());
            assert_eq!(
                hash(&a),
                hash(&shared),
                "equal memory carriers hash equally"
            );
            assert_eq!(a == b, left == right);
            if a == b {
                assert_eq!(hash(&a), hash(&b));
            }
        }
    }
    memory_matrix(&values);
}

/// A float call can store its argument root alone or also retain the
/// observation. Exercise both carriers even when both inputs select the
/// same machine argument.
fn float_calls_with_word(
    name: &str,
    value: &ProgramValue,
    word: &crate::kernel::SharedMachineIntegerTerm,
) -> [ProgramValue; 2] {
    let mut import = KernelTermImport::for_exact_field_inputs();
    let plain = import.program_value(value);
    let carried = import.argument(&PureFunctionArgument::from(word.clone()));
    assert_eq!(plain, carried);
    let format = KernelFloatType::Float32;
    [(plain, None), (carried, Some(word.clone()))]
        .map(|input| format.retain(KernelTerm::float_call(format, name.into(), vec![input])))
}

#[test]
fn float_calls_over_the_two_word_argument_forms_are_one_value() {
    let _session = VerificationSession::enter();
    let word = int32_var(Variable(998610));
    let values = float_calls_with_word(
        "storage_contract",
        &uint32_value(word.clone()),
        &shared_machine(MachineIntegerType::UInt32, word),
    );
    assert_eq!(values[0], values[1]);
    assert_eq!(hash(&values[0]), hash(&values[1]));
    for a in &values {
        for b in &values {
            let left = retained(a);
            let right = retained(b);
            assert_eq!(left == right, a == b);
            assert_eq!(left.cmp(&right), a.cmp(b));
            assert_eq!(left.same_native_value(&right), a == b);
            let memory_left = StoredMemoryValue::from(a.clone());
            let memory_right = StoredMemoryValue::from(b.clone());
            assert_eq!(memory_left.cmp(&memory_right), a.cmp(b));
            let mut native_key = std::collections::hash_map::DefaultHasher::new();
            ProgramStorageKey::native(a).hash_memory(&mut native_key);
            assert_eq!(hash(&memory_left), std::hash::Hasher::finish(&native_key));
            assert_eq!(memory_left.native(), a);
        }
    }
}

#[test]
fn stored_float_calls_keep_their_selected_argument_read_point() {
    for exact_first in [false, true] {
        let _session = VerificationSession::enter();
        let point = ExecutionState::new()
            .begin_function_entry_memory()
            .program_point();
        let address = Address::symbolic(Variable(998_613));
        let inputs = [exact_first, !exact_first].map(|exact| {
            let point = if exact {
                point.clone().for_exact_read()
            } else {
                point.clone().for_indexed_cell_read()
            };
            let format = KernelFloatType::Float64;
            let operand = KernelTerm::float_read(format, point, address.shared().clone());
            format.retain(KernelTerm::float_call(
                format,
                "stored_float_argument".into(),
                vec![(operand, None)],
            ))
        });
        let exports = KernelTermExport::float_export_count();
        let cells = [exact_first, !exact_first]
            .into_iter()
            .zip(&inputs)
            .map(|(exact, value)| {
                let local = StoredExecutionValue::from(value.clone());
                let cell = StoredMemoryValue::from(value.clone());
                let Some(KernelTermNode::FloatCall(call)) =
                    cell.value().shared().map(KernelTerm::node)
                else {
                    panic!("retained float call");
                };
                let KernelTermNode::FloatRead(read) = call.arguments[0].node() else {
                    panic!("retained float argument");
                };
                assert_eq!(read.parts().0.is_exact_read(), exact);
                assert_eq!(local.shared(), cell.value().shared());
                cell
            })
            .collect::<Vec<_>>();
        assert_eq!(cells[0], cells[1]);
        assert_eq!(cells[0].cmp(&cells[1]), std::cmp::Ordering::Equal);
        assert_eq!(hash(&cells[0]), hash(&cells[1]));
        assert_eq!(KernelTermExport::float_export_count(), exports);
        let location = Address::symbolic(Variable(998_614));
        let unrelated = Address::symbolic(Variable(998_615));
        let base = SymbolicMemory::new();
        let [first, second] = inputs.map(|value| base.clone().store(location.clone(), value));
        let second = second.store(unrelated, crate::kernel::test_terms::int32_literal_value(1));
        for (branch, expected) in [(&second, !exact_first), (&first, exact_first)] {
            let point = ProgramPoint::starting_at(branch);
            let seen_memory = point.seen_memory();
            let Some(ProgramValue::Float64(value)) =
                seen_memory.memory().indexed_stored_value(&location)
            else {
                panic!("stored Float64 call");
            };
            let KernelTermNode::FloatCall(call) = value.root().node() else {
                panic!("stored Float64 call");
            };
            assert_eq!(call.name, "stored_float_argument");
            let [argument] = call.arguments.as_slice() else {
                panic!("stored call's float argument");
            };
            assert!(matches!(call.shared_machine_arguments.as_slice(), [None]));
            let (point, cell, kind) = argument
                .float_read_parts()
                .expect("stored call's float read");
            assert_eq!(kind, LoadKind::Float64);
            assert_eq!(point.is_exact_read(), expected);
            assert_eq!(cell, &address);
            assert!(!value.root().has_cached_machine_leaf());
            assert!(!argument.has_cached_machine_leaf());
        }
    }
}

#[test]
fn stored_float_conversions_keep_their_selected_operand_read_point() {
    for exact_first in [false, true] {
        let _session = VerificationSession::enter();
        let point = ExecutionState::new()
            .begin_function_entry_memory()
            .program_point();
        let source = Address::symbolic(Variable(998_616));
        let target = Address::symbolic(Variable(998_617));
        let words = [exact_first, !exact_first].map(|exact| {
            let point = if exact {
                point.clone().for_exact_read()
            } else {
                point.clone().for_indexed_cell_read()
            };
            let operand =
                KernelTerm::float_read(KernelFloatType::Float32, point, source.shared().clone());
            let format = KernelFloatType::Float64;
            format.retain(KernelTerm::float_convert(format, ProgramType::Float32, operand).unwrap())
        });
        let keys = words.each_ref().map(|word| {
            let expected = ProgramStorageKey::native(word);
            let local = StoredExecutionValue::from(word.clone());
            let root = local.shared().expect("retained conversion");
            assert!(matches!(root.node(), KernelTermNode::FloatConvert { .. }));
            assert_eq!(ProgramStorageKey::shared(root), expected);
            expected
        });
        assert_eq!(keys[0], keys[1]);
        assert_eq!(keys[0].cmp(&keys[1]), std::cmp::Ordering::Equal);
        assert_eq!(hash(&keys[0]), hash(&keys[1]));
        let base = SymbolicMemory::new();
        let [first, second] = words.map(|word| base.clone().store(target.clone(), word));
        assert_eq!(first, second);
        for (branch, exact) in [(&second, !exact_first), (&first, exact_first)] {
            let point = ProgramPoint::starting_at(branch);
            let seen_memory = point.seen_memory();
            let Some(ProgramValue::Float64(value)) =
                seen_memory.memory().indexed_stored_value(&target)
            else {
                panic!("stored conversion");
            };
            let (name, operand) = value
                .root()
                .numeric_conversion_parts()
                .expect("stored conversion");
            assert_eq!(name, "c_float32_to_float64");
            let (point, cell, kind) = operand
                .float_read_parts()
                .expect("stored conversion operand");
            assert_eq!(kind, LoadKind::Float32);
            assert_eq!(point.is_exact_read(), exact);
            assert_eq!(cell, &source);
            assert!(!value.root().has_cached_machine_leaf());
            assert!(!operand.has_cached_machine_leaf());
        }
    }
}

#[test]
fn boolean_connective_keys_keep_native_condition_identity_and_order() {
    let _session = VerificationSession::enter();
    let a = crate::kernel::StoredConditionTerm::variable(Variable(998670));
    let b = crate::kernel::StoredConditionTerm::variable(Variable(998671));
    let cases = [
        crate::kernel::StoredConditionTerm::constant(false),
        a.clone(),
    ];
    let roots = cases
        .iter()
        .map(|term| term.kernel_operand())
        .chain([
            crate::kernel::StoredConditionTerm::boolean_if_raw(a.clone(), b.clone(), a.clone())
                .kernel_operand(),
            crate::kernel::StoredConditionTerm::boolean_equal_raw(a, b).kernel_operand(),
            KernelTerm::fixture_call(KernelType::Bool, "key_bool".into(), vec![]),
        ])
        .collect::<Vec<_>>();
    let native = roots
        .iter()
        .map(|root| ExecutionValue::Shared(root.clone()).into_native())
        .collect::<Vec<_>>();
    for (i, a) in roots.iter().enumerate() {
        for (j, b) in roots.iter().enumerate() {
            let left = StoredExecutionValue::from(ExecutionValue::Shared(a.clone()));
            let right = StoredExecutionValue::from(ExecutionValue::Shared(b.clone()));
            assert_eq!(left.cmp(&right), native[i].cmp(&native[j]));
            assert_eq!(left == right, native[i] == native[j]);
            let legacy = StoredExecutionValue::from(native[i].clone());
            assert_eq!(left, legacy);
            assert_eq!(hash(&left), hash(&legacy));
        }
    }
    memory_matrix(&native);
}

#[test]
fn integer_condition_storage_keys_preserve_written_order_and_hash() {
    use crate::kernel::{IntegerComparisonOperator as Op, IntegerTerm, SharedIntegerTerm};
    let _session = VerificationSession::enter();
    let left: SharedIntegerTerm = IntegerTerm::Variable(Variable(998672)).into();
    let right: SharedIntegerTerm = IntegerTerm::constant_i64(3).into();
    let mut cases = Vec::new();
    for (rank, operator) in [
        Op::LessThan,
        Op::LessEqual,
        Op::GreaterThan,
        Op::GreaterEqual,
        Op::Equal,
        Op::NotEqual,
    ]
    .into_iter()
    .enumerate()
    {
        for (a, b) in [(&left, &right), (&right, &left)] {
            let root = operator.written(a.clone(), b.clone()).kernel_operand();
            let key = root.condition_storage_key();

            let restored = KernelTermExport::stored_condition(&root).unwrap();
            let restored_key = restored.kernel_operand().condition_storage_key();
            assert_eq!(key, restored_key);
            assert_eq!(hash(&key), hash(&restored_key));
            cases.push((key, (rank, a.id(), b.id())));
        }
    }
    for (key, written) in &cases {
        for (other_key, other_written) in &cases {
            assert_eq!(key.cmp(other_key), written.cmp(other_written));
        }
    }
}

#[test]
fn stored_float_guards_enter_propositions_and_boolean_arguments_as_cold_roots() {
    use crate::kernel::{FloatClassification, KernelFloatType};
    let _session = VerificationSession::enter();
    let exports = KernelTermExport::machine_export_count();
    for (format, classification) in [
        (KernelFloatType::Float32, FloatClassification::Nan),
        (KernelFloatType::Float64, FloatClassification::Finite),
    ] {
        let word =
            KernelTerm::variable(KernelType::Program(format.program_type()), Variable(998699));
        let negative = KernelTerm::float_negate(format, word).unwrap();
        let guard = KernelTerm::float_classify(format, classification, negative).unwrap();
        let field = StoredConditionTerm::from_root(guard).unwrap();
        let root = field.root().unwrap();
        let Proposition::ConditionIs(proposition_guard, false) =
            Proposition::condition_is(field.clone(), false)
        else {
            panic!("expected the written false proposition");
        };
        assert_eq!(proposition_guard.root(), Some(root));
        let conditional = machine_if(&field, int32_literal(3), int32_literal(4));
        let KernelTermNode::If { arguments } = conditional.node() else {
            panic!("expected a symbolic machine conditional");
        };
        assert_eq!(&arguments[0], root);
        let crate::kernel::program_argument!(ProgramValue::Bool(word)) =
            KernelTermExport::default().argument(root).unwrap()
        else {
            panic!("expected a symbolic Boolean argument");
        };
        assert_eq!(
            word.cast_operand().map(|(_, condition)| condition),
            Some(root)
        );
    }
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

#[test]
fn boolean_address_predicate_owners_keep_the_root_after_rendering() {
    for warm in [false, true] {
        let weak = {
            let _session = VerificationSession::enter();
            let left = Address::symbolic(Variable(998697));
            let right = Address::symbolic(Variable(998698));
            let root =
                KernelTerm::address_equal_raw([left.shared().clone(), right.shared().clone()]);
            if warm {
                let _ = format!("{:?}", BooleanOperandView::Shared(&root));
            }
            let execution = ExecutionValue::Shared(root.clone());
            let local = StoredExecutionValue::from(execution.clone());
            let memory = StoredMemoryValue::from(execution);
            let crate::kernel::program_argument!(argument) =
                KernelTermExport::default().argument(&root).unwrap()
            else {
                panic!("expected a Boolean argument");
            };
            for value in [local.native_payload().unwrap(), memory.native(), &argument] {
                let ProgramValue::Bool(word) = value else {
                    panic!("expected a C Boolean");
                };
                assert_eq!(
                    word.cast_operand(),
                    Some((MachineIntegerType::UInt8, &root))
                );
            }
            root.downgrade()
        };
        assert!(weak.upgrade().is_none());
    }
}

#[test]
fn boolean_value_owners_retain_and_release_the_machine_comparison_root() {
    use crate::kernel::{CompareRelation, StoredConditionTerm};
    for inspect_first in [false, true] {
        let weak = {
            let _session = VerificationSession::enter();
            let format = MachineIntegerType::Int32;
            let left = int32_var(Variable(998677));
            let right = int32_literal(3);
            let field = StoredConditionTerm::written_machine_comparison(
                format,
                CompareRelation::GreaterThan,
                [&left, &right].map(view),
            );
            let root = field.root().unwrap().clone();
            let exports = KernelTermExport::machine_export_count();
            if inspect_first {
                let (carrier, relation, operands) = field.producer_view().comparison().unwrap();
                assert_eq!((carrier, relation), (format, CompareRelation::GreaterThan));
                assert_eq!(
                    operands.map(|value| value.written_leaf()),
                    [&left, &right].map(|root| view(root).written_leaf()),
                );
                assert!(!root.has_cached_machine_leaf());
            }
            let execution = ExecutionValue::Shared(root.clone());
            let local = StoredExecutionValue::from(execution.clone());
            let memory = StoredMemoryValue::from(execution);
            let descriptor = KernelTermExport::default().argument(&root).unwrap();
            let crate::kernel::program_argument!(argument) = descriptor else {
                panic!("Boolean argument");
            };
            for value in [local.native_payload().unwrap(), memory.native(), &argument] {
                let ProgramValue::Bool(word) = value else {
                    panic!("byte-sized Boolean word");
                };
                assert_eq!(
                    word.cast_operand(),
                    Some((MachineIntegerType::UInt8, &root))
                );
            }

            assert!(!root.has_cached_machine_leaf());
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            root.downgrade()
        };
        assert!(weak.upgrade().is_none());
    }
}

#[test]
fn deep_boolean_key_construction_and_drop_use_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(256 << 10)
        .spawn(|| {
            let _session = VerificationSession::enter();
            let atom = KernelTerm::variable(KernelType::Bool, Variable(998675));
            let other = KernelTerm::variable(KernelType::Bool, Variable(998676));
            let mut root = atom.clone();
            for _ in 0..4096 {
                root = KernelTerm::boolean_if_raw([atom.clone(), root, other.clone()]);
            }
            let value = StoredExecutionValue::from(ExecutionValue::Shared(root.clone()));
            assert!(!root.has_cached_native_argument());
            let _ = hash(&value);
            assert!(!root.has_cached_native_argument());
            drop(root);
            drop(value);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn float_operation_keys_preserve_native_order_and_payloads() {
    let _session = VerificationSession::enter();
    let mut roots = Vec::new();
    for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
        let atom =
            KernelTerm::variable(KernelType::Program(format.program_type()), Variable(998690));
        roots.push(atom.clone());
        roots.push(KernelTerm::float_negate(format, atom.clone()).unwrap());
        roots.push(
            KernelTerm::float_binary(
                format,
                FloatBinaryOperator::Add,
                [atom.clone(), atom.clone()],
            )
            .unwrap(),
        );
        roots.push(KernelTerm::float_call(
            format,
            "outer".into(),
            vec![(atom.clone(), None)],
        ));
        let integer =
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(998691));
        roots.push(KernelTerm::float_convert(format, ProgramType::Int32, integer).unwrap());
        // A newly added opaque native word keeps its identity and native
        // ordering even when carried by an unsupported legacy float input.
        let handle = KernelTerm::thread_handle(crate::kernel::primitives::ThreadHandleId(998696));
        let opaque = KernelTerm::opaque_float_replacement(format, &handle).unwrap();
        assert!(matches!(opaque.node(), KernelTermNode::ImportedScalar(_)));
        assert!(!handle.has_cached_machine_leaf());
        roots.push(opaque);
        let literal = |bits| float_literal(format, MachineIntegerType::Int32, bits);
        roots.push(KernelTerm::conditional_raw(
            KernelType::Program(format.program_type()),
            [
                StoredConditionTerm::variable(Variable(998692)).kernel_operand(),
                literal(1),
                literal(2),
            ],
        ));
    }
    let values = roots
        .iter()
        .map(|root| ExecutionValue::Shared(root.clone()).into_native())
        .collect::<Vec<_>>();
    for (i, a) in roots.iter().enumerate() {
        let a = StoredExecutionValue::from(ExecutionValue::Shared(a.clone()));
        let native = StoredExecutionValue::from(values[i].clone());
        assert_eq!(a, native);
        assert_eq!(hash(&a), hash(&native));
        for (j, b) in roots.iter().enumerate() {
            let b = StoredExecutionValue::from(ExecutionValue::Shared(b.clone()));
            assert_eq!(a.cmp(&b), values[i].cmp(&values[j]));
            assert_eq!(a == b, values[i] == values[j]);
        }
    }
    memory_matrix(&values);
}

#[test]
fn deep_float_key_construction_and_drop_use_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(256 << 10)
        .spawn(|| {
            let _session = VerificationSession::enter();
            let mut root =
                KernelTerm::variable(KernelType::Program(ProgramType::Float32), Variable(998695));
            for _ in 0..4096 {
                root = KernelTerm::float_negate(KernelFloatType::Float32, root).unwrap();
            }
            let stored = StoredExecutionValue::from(ExecutionValue::Shared(root.clone()));
            let exports = KernelTermExport::float_export_count();
            let _ = hash(&stored);
            assert_eq!(KernelTermExport::float_export_count(), exports);
            assert!(!root.has_cached_native_argument());
            drop(root);
            drop(stored);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn algebraic_storage_keys_preserve_native_order_and_carrier_classes() {
    let _session = crate::kernel::VerificationSession::enter();
    let variable = KernelMatch::test_scrutinee(vec![]);
    let ty = variable.algebraic_type.clone();
    let make = |node| AlgebraicTerm {
        algebraic_type: ty.clone(),
        node,
    };
    let mut values = vec![variable.clone()];
    for name in ["A", "B"] {
        for fields in [
            vec![],
            vec![AlgebraicValue::Algebraic(variable.clone())],
            vec![AlgebraicValue::Program(ProgramValue::Parameter(Box::new(
                variable.clone(),
            )))],
            vec![AlgebraicValue::Integer(IntegerTerm::Variable(Variable(
                998733,
            )))],
            vec![AlgebraicValue::Program(ProgramValue::Bool(
                crate::kernel::RetainedBool::byte_variable(Variable(998734)),
            ))],
        ] {
            values.push(make(AlgebraicTermNode::Constructor {
                variant: name.into(),
                fields,
            }));
        }
    }
    let word = int32_var(Variable(998735));
    for arg in [
        PureFunctionArgument::from(int32_value(word.clone())),
        PureFunctionArgument::from(shared_machine(MachineIntegerType::Int32, word)),
        PureFunctionArgument::algebraic(variable.clone()),
        PureFunctionArgument::from(ProgramValue::Parameter(Box::new(variable.clone()))),
    ] {
        values.push(make(AlgebraicTermNode::PureFunctionApplication {
            name: "key_call".into(),
            arguments: vec![arg],
        }));
    }
    let pointer = Pointer::new(
        Address::symbolic(Variable(998737)),
        ProgramType::Int32Pointer,
    );
    for pointer in [pointer.clone(), pointer] {
        values.push(make(AlgebraicTermNode::Constructor {
            variant: "Pointer".into(),
            fields: vec![AlgebraicValue::Program(ProgramValue::Pointer(pointer))],
        }));
    }
    for address in [998738, 998739] {
        values.push(make(AlgebraicTermNode::MemoryLoad {
            point: crate::kernel::ProgramPoint::at(&intern_memory(SymbolicMemory::new())),
            pointer: Box::new(Address::symbolic(Variable(address))),
        }));
    }
    let condition = crate::kernel::StoredConditionTerm::variable(Variable(998736));
    let branches = values[..3].to_vec();
    for branch in branches {
        values.push(make(AlgebraicTermNode::If {
            condition: condition.clone(),
            then_term: Box::new(branch.clone()),
            else_term: Box::new(variable.clone()),
        }));
    }
    for binding in [
        AlgebraicValue::Algebraic(variable.clone()),
        AlgebraicValue::Program(ProgramValue::Parameter(Box::new(variable.clone()))),
    ] {
        values.push(make(AlgebraicTermNode::Match {
            scrutinee: Box::new(variable.clone()),
            arms: vec![AlgebraicResultMatchArm {
                variant: "Arm".into(),
                bindings: vec![binding],
                body: variable.clone(),
                binding_names: BindingNames::written(&["ignored".into()]),
            }],
        }));
    }
    let natives: Vec<_> = values
        .iter()
        .map(|value| ProgramValue::Parameter(Box::new(value.clone())))
        .collect();
    // Constructing a word argument from a value or its observation yields the same call.
    assert_eq!(natives[11], natives[12]);
    let shared: Vec<_> = values
        .iter()
        .map(|value| {
            StoredExecutionValue::from(ExecutionValue::Shared(
                KernelTermImport::default().algebraic(value),
            ))
        })
        .collect();
    let native: Vec<_> = natives
        .iter()
        .cloned()
        .map(StoredExecutionValue::from)
        .collect();
    let exports = KernelTermExport::algebraic_export_count();
    for i in 0..values.len() {
        for j in 0..values.len() {
            let expected = natives[i].cmp(&natives[j]);
            assert_eq!(shared[i].cmp(&shared[j]), expected, "shared {i}/{j}");
            assert_eq!(native[i].cmp(&shared[j]), expected, "mixed {i}/{j}");
            assert_eq!(native[i] == shared[j], expected.is_eq());
            if expected.is_eq() {
                assert_eq!(hash(&native[i]), hash(&shared[j]));
            }
        }
        assert!(!shared[i].shared().unwrap().has_cached_native_argument());
    }
    assert_eq!(KernelTermExport::algebraic_export_count(), exports);
    memory_matrix(&natives);
}

#[test]
fn deep_algebraic_storage_keys_use_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(|| {
            let _session = crate::kernel::VerificationSession::enter();
            let native = KernelMatch::test_scrutinee(vec![]);
            let mut root = KernelTermImport::default().algebraic(&native);
            for _ in 0..4096 {
                root = KernelConstructor {
                    algebraic_type: native.algebraic_type.clone(),
                    variant: "Deep".into(),
                    fields: vec![root],
                }
                .into_term();
            }
            let stored = StoredExecutionValue::from(ExecutionValue::Shared(root));
            let _ = hash(&stored);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn complete_word_keys_keep_numeric_carriers_provenance_and_tags() {
    use std::collections::{BTreeMap, HashMap};
    let _session = VerificationSession::enter();
    let address = Address::symbolic(Variable(998755));
    let pointer = Pointer::new(address, ProgramType::Int32Pointer);
    let word = uint64_literal(17);
    let mut values = vec![ProgramValue::Void];
    for numeric in [
        ProgramValue::Int64(crate::kernel::RetainedInt64::from_test_root(word.clone())),
        ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_root(word)),
    ] {
        for kind in [
            PointerIntegerKind::Exact,
            PointerIntegerKind::Tagged,
            PointerIntegerKind::unchanged_word(),
            PointerIntegerKind::Word {
                changed_bits: 8,
                unchecked: Vec::new(),
            },
        ] {
            for pointer in [
                pointer.clone(),
                pointer.clone().with_type(ProgramType::VoidPointer),
                pointer
                    .clone()
                    .with_provenance(Address::symbolic(Variable(998756))),
            ] {
                values.push(ProgramValue::PointerInteger(PointerIntegerValue {
                    numeric: Box::new(numeric.clone()),
                    pointer: Box::new(pointer),
                    kind: kind.clone(),
                }));
            }
        }
    }
    let native: Vec<_> = values.iter().map(ProgramStorageKey::native).collect();
    let retained: Vec<_> = values
        .iter()
        .map(|value| {
            let root =
                KernelTermImport::default().argument(&PureFunctionArgument::from(value.clone()));
            ProgramStorageKey::shared(&root)
        })
        .collect();
    for (insert, probe) in [(&native, &retained), (&retained, &native)] {
        let ordered: BTreeMap<_, _> = insert.iter().zip(&values).collect();
        let hashed: HashMap<_, _> = insert.iter().zip(&values).collect();
        for (i, key) in probe.iter().enumerate() {
            assert_eq!(ordered.get(key), Some(&&values[i]));
            assert_eq!(hashed.get(key), Some(&&values[i]));
            for (j, other) in insert.iter().enumerate() {
                assert_eq!(key.cmp(other), values[i].cmp(&values[j]));
            }
            assert_eq!(
                hash(&StoredMemoryValue::from(values[i].clone())),
                hash(&values[i])
            );
        }
    }
}

#[test]
fn pointer_storage_keys_preserve_the_complete_native_identity_tuple() {
    let _session = VerificationSession::enter();
    let pointer = Pointer::new(
        Address::symbolic(Variable(998750)),
        ProgramType::Int32Pointer,
    );
    let other = Address::symbolic(Variable(998751));
    let mut values = vec![
        pointer.clone(),
        pointer.clone(),
        pointer.clone().with_type(ProgramType::VoidPointer),
        pointer.clone().with_provenance(other.clone()),
        pointer.clone().with_bounds_owner(Some(other.clone())),
        pointer.clone().with_root_bounds(),
        pointer
            .clone()
            .with_root_bounds()
            .with_bounds_owner(Some(other.clone())),
    ];
    for width in [0, 1, 8] {
        values.push(pointer.clone().with_bounds(Some(SubobjectBounds::new(
            other.clone(),
            &int32_literal(width),
        ))));
    }
    for offset in [
        AddressOffset::constant(-1),
        AddressOffset::constant(0),
        AddressOffset::variable(Variable(998752)),
        AddressOffset::raw_add(
            AddressOffset::variable(Variable(998752)),
            AddressOffset::constant(1),
        ),
        scaled_int32_node(int32_var(Variable(998753)), 4),
        scaled_int64_node(int32_var(Variable(998754)), 8, false),
        scaled_int64_node(int32_var(Variable(998754)), 8, true),
    ] {
        values.push(Pointer::new(
            other.with_offset(offset),
            ProgramType::Int32Pointer,
        ));
    }
    let natives: Vec<_> = values.iter().cloned().map(ProgramValue::Pointer).collect();
    let shared: Vec<_> = natives
        .iter()
        .cloned()
        .map(|value| StoredExecutionValue::from(ExecutionValue::retain_formed_pointer(value)))
        .collect();
    let stored: Vec<_> = natives
        .iter()
        .cloned()
        .map(StoredExecutionValue::from)
        .collect();
    let exports = KernelTermExport::machine_export_count();
    for i in 0..values.len() {
        for j in 0..values.len() {
            let expected = natives[i].cmp(&natives[j]);
            assert_eq!(shared[i].cmp(&shared[j]), expected, "shared {i}/{j}");
            assert_eq!(stored[i].cmp(&shared[j]), expected, "mixed {i}/{j}");
            assert_eq!(stored[i] == shared[j], expected.is_eq());
            if expected.is_eq() {
                assert_eq!(hash(&stored[i]), hash(&shared[j]));
            }
        }
        assert!(!shared[i].shared().unwrap().has_cached_native_argument());
    }
    // The selected scalar subobject widths use their explicit compatibility
    // reader; no enclosing pointer descriptor is produced.
    assert!(KernelTermExport::machine_export_count() - exports <= 3);
    memory_matrix(&natives);
}

#[test]
fn deep_pointer_storage_keys_use_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(256 * 1024)
        .spawn(|| {
            use crate::kernel::{KernelAddressOffset, SharedAddress};
            let _session = VerificationSession::enter();
            let value = Pointer::new(
                Address::symbolic(Variable(998755)),
                ProgramType::Int32Pointer,
            )
            .into_shared();
            let mut payload = value.node().clone();
            let atom = KernelAddressOffset::Variable(Variable(998756))
                .into_shared()
                .unwrap();
            let mut offset = atom.clone();
            for _ in 0..4096 {
                offset = KernelAddressOffset::Add([offset, atom.clone()])
                    .into_shared()
                    .unwrap();
            }
            payload.address = SharedAddress::new(payload.address.block(), offset);
            payload.provenance = payload.address.clone();
            let stored = StoredExecutionValue::from(ExecutionValue::Shared(
                KernelTerm::shared_pointer_value(SharedPointer::new(payload)),
            ));
            let _ = hash(&stored);
            assert!(!stored.shared().unwrap().has_cached_native_argument());
        })
        .unwrap()
        .join()
        .unwrap();
}

/// Memory cells compare equally when the same word argument was constructed
/// from a program value in one call and from an observation in the other.
#[test]
fn memory_cells_over_the_two_word_argument_forms_are_one_cell() {
    let _session = VerificationSession::enter();
    let word = int32_var(Variable(998795));
    let format = MachineIntegerType::UInt32;
    let call = |arg| {
        uint32_value(written_mixed_call(
            format,
            "memory_carrier_key",
            vec![arg],
            crate::kernel::DeclaredResultType::int32(),
        ))
    };
    let a = call(PureFunctionArgument::from(uint32_value(word.clone())));
    let b = call(PureFunctionArgument::from(shared_machine(format, word)));
    assert_eq!(a, b);
    assert_eq!(
        StoredExecutionValue::from(a.clone()),
        StoredExecutionValue::from(b.clone())
    );
    let cells = [
        StoredMemoryValue::from(a.clone()),
        StoredMemoryValue::from(b.clone()),
    ];
    assert_eq!(cells[0], cells[1]);
    assert_eq!(hash(&cells[0]), hash(&cells[1]));
    assert_eq!(cells[0].cmp(&cells[1]), a.cmp(&b));
    let root = KernelTermImport::default().argument(&PureFunctionArgument::from(b));
    let retained = StoredMemoryValue::from(ExecutionValue::Shared(root));
    assert_eq!(cells[1], retained);
    assert_eq!(hash(&cells[1]), hash(&retained));
}

#[test]
fn memory_hash_collisions_still_compare_values() {
    #[derive(Default)]
    struct Collision;
    impl Hasher for Collision {
        fn finish(&self) -> u64 {
            0
        }
        fn write(&mut self, _: &[u8]) {}
    }
    let _session = VerificationSession::enter();
    let values = [
        0,
        0x8000000000000000,
        0x7ff8000000000001,
        0x7ff8000000000002,
    ]
    .map(|bits| crate::kernel::float64(crate::kernel::FloatWord::uint64_bits(bits)));
    let mut map = std::collections::HashMap::<
        StoredMemoryValue,
        usize,
        std::hash::BuildHasherDefault<Collision>,
    >::default();
    for (i, value) in values.iter().enumerate() {
        map.insert(StoredMemoryValue::from(value.clone()), i);
    }
    assert_eq!(map.len(), values.len());
    for (i, value) in values.iter().enumerate() {
        let root = KernelTermImport::default().argument(&PureFunctionArgument::from(value.clone()));
        assert_eq!(
            map.get(&StoredMemoryValue::from(ExecutionValue::Shared(root))),
            Some(&i)
        );
    }
}

#[test]
fn mixed_call_storage_keys_keep_each_arguments_written_read() {
    // Each order builds its calls in a fresh session: one spelling built
    // twice is one leaf, whose outputs the first order already opened.
    for first in [false, true] {
        let _session = VerificationSession::enter();
        let point = ExecutionState::new()
            .begin_function_entry_memory()
            .program_point();
        let address = Address::symbolic(Variable(998807));
        let store = |exact| {
            let point = if exact {
                point.clone().for_exact_read()
            } else {
                point.clone().for_indexed_cell_read()
            };
            let format = MachineIntegerType::UInt8;
            let call = crate::kernel::test_terms::written_mixed_slots(
                format,
                "observe",
                [crate::kernel::ApplicationSlot::scalar_fixture(
                    selected_uint64_read(point, &address),
                )],
                crate::kernel::DeclaredResultType::int32(),
            );
            let value = machine_value(format, call);
            let key = ProgramStorageKey::native(&value);
            let stored = RetainedProgramValue::from(value);
            assert_eq!(stored.storage_key(), &key);
            let root = stored.root().expect("retained mixed call");
            let Some(WrittenWordSlot::MixedCall(call)) = root.node().written_word_slot() else {
                panic!("selected mixed call");
            };
            assert!(!call.has_native_output());
            assert!(!stored.has_written_machine_output());
            stored
        };
        let a = store(first);
        let b = store(!first);
        assert_eq!(a.storage_key(), b.storage_key());
        for (stored, exact) in [(b, !first), (a, first)] {
            let root = stored.root().expect("stored byte");
            assert_eq!(root.ty(), &KernelType::Program(ProgramType::UInt8));
            let call = root.node().written_word_mixed_call().expect("stored call");
            let (
                "observe",
                [crate::kernel::primitives::ApplicationSlot::Scalar { producer, output }],
            ) = call.parts()
            else {
                panic!("retained scalar argument")
            };
            let (carrier, read) = producer.written_machine_read().expect("written read");
            let (point, cell, kind) = read.written_read_parts();
            assert_eq!(carrier, MachineIntegerType::UInt64);
            assert_eq!((cell, kind), (&address, LoadKind::Bits64));
            assert_eq!(point.is_exact_read(), exact);
            assert!(output.get().is_none());
            assert!(!call.has_native_output());
            assert!(!stored.has_written_machine_output());
        }
    }
}

#[test]
fn narrow_read_over_write_borrows_the_logged_producer() {
    use crate::kernel::eval::record_read_access_width;

    for carrier in [MachineIntegerType::Int8, MachineIntegerType::UInt32] {
        let _session = VerificationSession::enter();
        let ty = carrier.program_type();
        let kind = LoadKind::of_type(ty).unwrap();
        let source = Address::symbolic(Variable(998_922));
        let destination = SymbolicMemory::local_pointer("narrow_read_over_write");
        let initial = ExecutionState::new()
            .with_memory(SymbolicMemory::new().with_block(destination.base.clone(), 4))
            .begin_function_entry_memory();
        let selected = initial.program_point().for_exact_read();
        let read = |point, address: &Address| {
            let read = crate::kernel::KernelMemoryRead::at(point, address).written_read(kind);
            crate::kernel::KernelTerm::from_owned_machine_read(carrier, read)
        };
        let original = read(selected.clone(), &source);
        record_read_access_width(&selected, &source, kind, ty.byte_width());
        let cell_value = crate::kernel::wrap_machine_root(carrier, &original)
            .expect("registered narrow read at its written carrier");
        let state = initial.clone().with_memory(
            initial
                .memory()
                .clone()
                .store(destination.clone(), cell_value),
        );
        let point = state.program_point().for_exact_read();
        let observed = read(point.clone(), &destination);
        let derivation = point.seen_memory().derivation().expect("logged store");
        let crate::kernel::primitives::MemoryDerivation::Store { value, .. } = derivation.as_ref()
        else {
            panic!("stored read");
        };
        assert!(value.written_machine_read().is_some(), "held producer");
        let facts = crate::kernel::PureFactContext::new();
        let proves = |expected| {
            crate::kernel::explicit_atomic_equality_from_memory_derivations_views(
                MachineOperandView::Shared(&observed),
                MachineOperandView::Shared(expected),
                &facts,
            )
        };
        if carrier == MachineIntegerType::UInt32 {
            assert!(
                !proves(&original),
                "unrecorded width cannot use a four-byte store"
            );
        }
        record_read_access_width(&point, &destination, kind, ty.byte_width());
        let loads = crate::kernel::interned_load_contents();
        assert!(value.0.word_output.get().is_none());
        assert!(proves(&original));
        assert!(
            value.0.word_output.get().is_none(),
            "the exact read comparison keeps the store cold"
        );
        assert_eq!(crate::kernel::interned_load_contents(), loads);

        let other = read(selected, &source.offset_by_bytes(4));
        assert!(
            !proves(&other),
            "a distinct source read cannot prove equality"
        );
    }
}

#[test]
fn narrow_union_memo_hit_keeps_the_checked_read_cold() {
    use crate::kernel::eval::{
        capture_load_variable_registry, restore_load_variable_registry, select_exact_scalar_cell,
    };
    use crate::kernel::memory_history::{
        atomic_canonicalization_term_visits, canonical_memory_deep,
        reset_atomic_canonicalization_term_visits,
    };

    for (carrier, opposite_kind) in [
        (MachineIntegerType::Int8, LoadKind::UInt8),
        (MachineIntegerType::UInt32, LoadKind::Int32),
    ] {
        let _session = VerificationSession::enter();
        let unregistered = capture_load_variable_registry();
        let ty = carrier.program_type();
        let bytes = ty.byte_width();
        let kind = LoadKind::of_type(ty).unwrap();
        let source = Address::symbolic(Variable(998_924));
        let intermediate = SymbolicMemory::local_pointer("narrow_union_source");
        let initial = ExecutionState::new()
            .with_memory(SymbolicMemory::new().with_block(intermediate.base.clone(), bytes))
            .begin_function_entry_memory();
        let selected = initial.program_point().for_exact_read();
        let expected = select_exact_scalar_cell(&selected, &source, kind, bytes).written_read(kind);
        let source_value =
            crate::kernel::wrap_machine_root(carrier, &expected.integer_operand().unwrap())
                .unwrap();
        let intermediate_memory = initial
            .memory()
            .clone()
            .store(intermediate.clone(), source_value.clone());
        let state = initial.with_memory(intermediate_memory);
        let root = select_exact_scalar_cell(&state.program_point(), &intermediate, kind, bytes)
            .written_read(kind)
            .integer_operand()
            .unwrap();
        let make_union = |name, observed| {
            let address = SymbolicMemory::local_pointer(name);
            let mut memory = SymbolicMemory::new().store_retained_union_views(
                address.clone(),
                bytes,
                vec![(address.clone(), ty, root.clone().into())],
            );
            let key = (address, ty);
            if observed {
                std::sync::Arc::make_mut(&mut memory.union_cells)
                    .insert(key.clone(), StoredMemoryValue::observed(root.clone()));
            }
            (memory, key)
        };
        let output_is_cold = |value: &StoredMemoryValue| value.0.word_output.get().is_none();
        let check_read = |actual: &StoredMemoryValue| {
            let read = actual.written_machine_read().unwrap();
            let (point, address, read_kind) = read.written_read_parts();
            assert!(point.written_read_key() == selected.written_read_key());
            assert_eq!((address, read_kind), (&source, kind));
            assert_eq!(read.identity(), expected.identity());
            assert_eq!(actual.byte_width(), bytes);
            assert_eq!(actual.program_type(), ty);
        };

        let (first, first_key) = make_union("narrow_memo_miss", false);
        reset_atomic_canonicalization_term_visits();
        let canonical = canonical_memory_deep(&first);
        check_read(canonical.union_cells.get(&first_key).unwrap());
        assert_eq!(atomic_canonicalization_term_visits(), 1);

        let opposite = crate::kernel::KernelMemoryRead::at(selected.clone(), &source)
            .written_read(opposite_kind);
        let original = first.union_cells.get(&first_key).unwrap();
        assert!(original.with_memoized_narrow_read(&opposite).is_none());
        if bytes == 4 {
            let unrecorded =
                crate::kernel::KernelMemoryRead::at(selected.clone(), &source.offset_by_bytes(4))
                    .written_read(kind);
            assert!(original.with_memoized_narrow_read(&unrecorded).is_none());
        }
        let registered = capture_load_variable_registry();
        let loads = crate::kernel::interned_load_contents();
        let exports = KernelTermExport::machine_export_count();
        for name in ["narrow_memo_hit", "narrow_memo_restored"] {
            let (memory, key) = make_union(name, true);
            let canonical = canonical_memory_deep(&memory);
            let actual = canonical.union_cells.get(&key).unwrap();
            check_read(actual);
            assert!(actual.is_observed());
            let direct = StoredMemoryValue::observed(source_value.clone());
            assert_eq!(actual.cmp(&direct), std::cmp::Ordering::Equal);
            assert_eq!(hash(actual), hash(&direct));
            assert!(output_is_cold(actual));
            assert!(output_is_cold(memory.union_cells.get(&key).unwrap()));
            assert_eq!(atomic_canonicalization_term_visits(), 1);
            assert_eq!(crate::kernel::interned_load_contents(), loads);
            assert_eq!(KernelTermExport::machine_export_count(), exports);

            restore_load_variable_registry(&unregistered);
            assert!(original.with_memoized_narrow_read(&expected).is_none());
            restore_load_variable_registry(&registered);
        }
    }
}

#[test]
fn narrow_store_comparison_keeps_distinct_versions_and_held_reads() {
    use crate::kernel::eval::{
        capture_load_variable_registry, restore_load_variable_registry, select_exact_scalar_cell,
    };
    use crate::kernel::memory_history::{AtomicMemoryLoadEqualityEvidence, touch_load_equality};

    for (carrier, wrong) in [
        (MachineIntegerType::Int8, LoadKind::UInt8),
        (MachineIntegerType::UInt32, LoadKind::Int32),
    ] {
        let _session = VerificationSession::enter();
        let before_reads = capture_load_variable_registry();
        let ty = carrier.program_type();
        let bytes = ty.byte_width();
        let kind = LoadKind::of_type(ty).unwrap();
        let source = SymbolicMemory::local_pointer("source");
        let cell = SymbolicMemory::local_pointer("destination");
        let marker = SymbolicMemory::local_pointer("marker");
        let initial = ExecutionState::new()
            .with_memory(
                SymbolicMemory::new()
                    .with_block(source.base.clone(), bytes)
                    .with_block(cell.base.clone(), bytes)
                    .with_block(marker.base.clone(), 1),
            )
            .begin_function_entry_memory();
        let original = initial.program_point().for_exact_read();
        let value = |root: &KernelTerm| crate::kernel::wrap_machine_root(carrier, root).unwrap();
        let literal = |bits| value(&KernelTerm::machine_word(carrier, bits));
        let read = |point| {
            select_exact_scalar_cell(point, &source, kind, bytes)
                .written_read(kind)
                .integer_operand()
                .unwrap()
        };
        let store = |state: &ExecutionState, address: &Address, value| {
            state
                .clone()
                .with_memory(state.memory().clone().store(address.clone(), value))
        };
        let held = read(&original);
        let first = store(&initial, &cell, value(&held));
        let replaced = store(&first, &cell, literal(0));
        let changed = store(&replaced, &marker, crate::kernel::uint8(1));
        let second = store(&changed, &cell, value(&held));
        let source_changed = store(&second, &source, literal(1));
        let different = read(&source_changed.program_point().for_exact_read());
        assert_ne!(held, different, "distinct writes version the source read");
        let third = store(&source_changed, &cell, value(&different));
        let first = first.program_point().for_exact_read();
        let second = second.program_point().for_exact_read();
        let third = third.program_point().for_exact_read();
        for point in [&first, &second, &third] {
            for reading in [kind, wrong] {
                select_exact_scalar_cell(point, &cell, reading, bytes).written_read(reading);
            }
        }
        let logged = |point: &ProgramPoint| {
            let step = point.seen_memory().derivation().expect("logged store");
            let crate::kernel::primitives::MemoryDerivation::Store { value, .. } = step.as_ref()
            else {
                panic!("stored narrow read");
            };
            value.clone()
        };
        let is_cold = |stored: &StoredMemoryValue| {
            stored.written_machine_read().is_some() && stored.0.word_output.get().is_none()
        };
        let cells = [&first, &second, &third].map(logged);
        let loads = crate::kernel::interned_load_contents();
        let exports = KernelTermExport::machine_export_count();
        assert!(cells.iter().all(is_cold));
        assert!(matches!(
            touch_load_equality(&first, &second, &cell, kind),
            Some(AtomicMemoryLoadEqualityEvidence::ShownValue)
        ));
        assert!(touch_load_equality(&first, &third, &cell, kind).is_none());
        assert!(cells.iter().all(is_cold));
        assert_eq!(crate::kernel::interned_load_contents(), loads);
        assert_eq!(KernelTermExport::machine_export_count(), exports);

        // The opposite signedness still uses the ordinary reinterpretation.
        assert!(matches!(
            touch_load_equality(&first, &second, &cell, wrong),
            Some(AtomicMemoryLoadEqualityEvidence::ShownValue)
        ));
        assert!(touch_load_equality(&first, &third, &cell, wrong).is_none());
        assert!(touch_load_equality(&first, &second, &cell, LoadKind::Float64).is_none());
        let held = cells[0].written_machine_read().unwrap().into_owned();
        let registered = capture_load_variable_registry();
        restore_load_variable_registry(&before_reads);
        assert!(cells[0].narrow_read_carrier(&held).is_none());
        restore_load_variable_registry(&registered);
        assert_eq!(cells[0].narrow_read_carrier(&held), Some(carrier));
        assert!(matches!(
            touch_load_equality(&first, &second, &cell, kind),
            Some(AtomicMemoryLoadEqualityEvidence::ShownValue)
        ));
    }
}

#[test]
fn shared_machine_arguments_keep_the_program_carrier_order_and_hash_fields() {
    use crate::kernel::execution_value::storage_keys::ArgumentKey;
    use std::collections::hash_map::DefaultHasher;

    let _session = VerificationSession::enter();
    let address = Address::symbolic(Variable(998_985));
    let mut values = vec![
        machine_literal_value(MachineIntegerType::UInt64, 23).complete_word(address.clone()),
        ProgramValue::Void,
        ProgramValue::bool_constant(false),
        ProgramValue::bool_constant(true),
        crate::kernel::float32(crate::kernel::FloatWord::uint32_bits(0x8000_0000)),
        crate::kernel::float64(crate::kernel::FloatWord::uint64_bits(0x7ff8_0000_0000_0001)),
        ProgramValue::Pointer(Pointer::new(address, ProgramType::Int32Pointer)),
    ];
    for format in [
        MachineIntegerType::Int8,
        MachineIntegerType::UInt8,
        MachineIntegerType::Int16,
        MachineIntegerType::UInt16,
        MachineIntegerType::Int32,
        MachineIntegerType::UInt32,
        MachineIntegerType::Int64,
        MachineIntegerType::UInt64,
        MachineIntegerType::Int128,
        MachineIntegerType::UInt128,
    ] {
        values.push(machine_literal_value(format, 23));
        values.push(format.symbolic_value(Variable(998_986)));
    }
    let exports = KernelTermExport::machine_export_count();
    let integer = PureFunctionArgument::Integer(IntegerTerm::constant_i64(23).into());
    let arguments: Vec<_> = values
        .iter()
        .map(|value| {
            let (argument, expected_hash) =
                if let Some((format, root)) = value.written_integer_root() {
                    let word = SharedMachineIntegerTerm::from_shared(format, root.clone()).unwrap();
                    let expected = ArgumentKey::Program(ProgramStorageKey::native(value));
                    let converted = PureFunctionArgument::from(value.clone());
                    let PureFunctionArgument::SharedMachine(crate::kernel::MachineCallArgument(
                        selected,
                    )) = &converted
                    else {
                        panic!("expected a machine argument for {format:?}");
                    };
                    assert_eq!(selected.ty(), format);
                    assert_eq!(selected.producer(), root);
                    assert_eq!(converted, PureFunctionArgument::from(word));
                    assert_eq!(ArgumentKey::native(&converted), expected);
                    (converted, hash(&expected))
                } else {
                    let mut state = DefaultHasher::new();
                    0isize.hash(&mut state);
                    value.hash(&mut state);
                    (PureFunctionArgument::from(value.clone()), state.finish())
                };
            assert_eq!(hash(&argument), expected_hash, "{value:?}");
            if value.written_integer_root().is_some()
                || matches!(
                    value,
                    ProgramValue::Float32(_)
                        | ProgramValue::Float64(_)
                        | ProgramValue::PointerInteger(_)
                )
            {
                let slot = RetainedProgramValue::boxed_scalar(value.clone());
                let mut state = DefaultHasher::new();
                slot.hash_scalar_argument(&mut state);
                assert_eq!(state.finish(), expected_hash, "{value:?}");
                assert!(!slot.has_written_machine_output());
                assert!(!slot.has_pointer_integer_output());
            }
            assert!(argument < integer);
            argument
        })
        .collect();
    for (left, a) in values.iter().zip(&arguments) {
        for (right, b) in values.iter().zip(&arguments) {
            assert_eq!(a == b, left == right, "{left:?} vs {right:?}");
            assert_eq!(a.cmp(b), left.cmp(right), "{left:?} vs {right:?}");
        }
    }
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

/// At every integer format, a program value and a machine observation
/// must produce the same argument. Check their order against every other
/// format and the keys of calls with and without a retained observation.
#[test]
fn word_arguments_are_one_argument_in_both_forms_at_every_format() {
    use std::cmp::Ordering;
    let _session = VerificationSession::enter();
    let formats = [
        MachineIntegerType::Int8,
        MachineIntegerType::Int16,
        MachineIntegerType::Int32,
        MachineIntegerType::UInt8,
        MachineIntegerType::UInt16,
        MachineIntegerType::UInt32,
        MachineIntegerType::Int64,
        MachineIntegerType::UInt64,
        MachineIntegerType::Int128,
        MachineIntegerType::UInt128,
    ];
    let mut pairs = Vec::new();
    for (index, format) in formats.into_iter().enumerate() {
        for variable in [998_960 + 2 * index as u64, 998_961 + 2 * index as u64] {
            let input = format.symbolic_value(Variable(variable));
            let machine = shared_machine(format, machine_variable(format, Variable(variable)));
            let value = PureFunctionArgument::from(input.clone());
            let shared = PureFunctionArgument::from(machine.clone());
            let PureFunctionArgument::SharedMachine(crate::kernel::MachineCallArgument(selected)) =
                &value
            else {
                panic!("expected a shared word at {format:?}");
            };
            assert_eq!(selected.ty(), format);
            assert_eq!(selected.producer(), machine.producer());
            assert_eq!(value, shared, "{format:?}");
            assert_eq!(value.cmp(&shared), Ordering::Equal, "{format:?}");
            assert_eq!(hash(&value), hash(&shared), "{format:?}");
            let calls = float_calls_with_word("word_argument_forms", &input, &machine);
            assert_eq!(calls[0], calls[1], "{format:?}");
            assert_eq!(hash(&calls[0]), hash(&calls[1]), "{format:?}");
            assert_eq!(
                StoredMemoryValue::from(calls[0].clone()),
                StoredMemoryValue::from(calls[1].clone()),
                "{format:?}"
            );
            pairs.push((value, shared));
        }
    }
    for (left_value, left_shared) in &pairs {
        for (right_value, right_shared) in &pairs {
            let order = left_value.cmp(right_value);
            assert_eq!(left_shared.cmp(right_shared), order);
            assert_eq!(left_value.cmp(right_shared), order);
            assert_eq!(left_shared.cmp(right_value), order);
        }
    }
}

/// A fact about a written word call applies to the stored call.
#[test]
fn a_fact_about_a_written_word_call_applies_to_the_stored_call() {
    use crate::kernel::equality_graph::EqualityGraph;

    let _session = VerificationSession::enter();
    let format = MachineIntegerType::UInt64;
    let sized = KernelTerm::machine_word(MachineIntegerType::UInt32, 5)
        .with_machine_observation_type(format);
    let unsized_argument = int32_var(Variable(997_811));
    let seven = KernelTerm::machine_word(format, 7);
    let exports = KernelTermExport::machine_export_count();
    for (argument, carrier) in [
        (sized, Some(MachineIntegerType::UInt32)),
        (unsized_argument, None),
    ] {
        let slot = || WrittenWordSlot::rewritten_argument(argument.clone()).unwrap();
        let call = KernelTerm::written_word_call(format, "opaque_word".into(), [slot()]);
        let selected = KernelTerm::from_written_word_slot(
            format,
            WrittenWordSlot::untyped_call("opaque_word".into(), [slot()]),
        );
        let retained = RetainedProgramValue::from(ExecutionValue::Shared(selected));
        let root = retained.producer_root().expect("stored word call");
        let (_, arguments) = view(&root).word_call().unwrap();
        assert_eq!(arguments.argument(0).unwrap().0, carrier);
        let mut graph = EqualityGraph::default();
        assert!(!graph.are_uint64_equal(view(&root), view(&seven)));
        graph.add_uint64_equality(view(&call), view(&seven));
        assert!(
            graph.are_uint64_equal(view(&root), view(&seven)),
            "{call:?}"
        );
        if let Some(written) = carrier {
            let typed = |bits| {
                KernelTerm::machine_word_call(
                    format,
                    "opaque_word".into(),
                    vec![KernelTerm::machine_word(written, bits)],
                )
            };
            assert!(graph.are_uint64_equal(view(&typed(5)), view(&seven)));
            assert!(!graph.are_uint64_equal(view(&typed(6)), view(&seven)));
        }
        assert!(!call.node().written_call_has_native_output());
        assert!(!root.node().written_call_has_native_output());
        assert!(!retained.has_written_machine_output());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}
