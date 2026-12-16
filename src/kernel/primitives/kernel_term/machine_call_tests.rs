use super::*;
use crate::kernel::test_terms::*;

fn selected_call_arguments(root: &KernelTerm, expected: &str) -> Vec<PureFunctionArgument> {
    let KernelTermNode::Call { name, arguments } = root.node() else {
        panic!("typed mixed call")
    };
    assert_eq!(name, expected);
    let before = KernelTermExport::machine_export_count();
    let selected = KernelTermExport::default().machine_call_arguments(arguments);
    assert_eq!(KernelTermExport::machine_export_count(), before);
    selected
}

/// Builds the exact and indexed widened mixed calls of
/// `cast_of_equal_mixed_calls_keeps_each_written_array_read` in a fresh
/// session and returns their cast roots.
fn widened_exact_mixed_call_roots() -> [KernelTerm; 2] {
    let point = ProgramPoint::starting_at(&SymbolicMemory::new());
    let address = Address::symbolic(Variable(995_805));
    [
        point.clone().for_exact_read(),
        point.for_indexed_cell_read(),
    ]
    .map(|at| {
        let call = SharedMachineIntegerTerm::from_click_application(
            MachineIntegerType::Int32,
            SharedPureApplication::intern_carried(
                "fingerprinted_array_element".into(),
                vec![
                    PureFunctionArgument::Integer(IntegerTerm::constant_i64(4).into()),
                    PureFunctionArgument::ArrayRef {
                        point: Some(at),
                        pointer: ProgramValue::Pointer(Pointer::new(
                            address.clone(),
                            ProgramType::Int32Pointer,
                        )),
                        element_type: ProgramType::Int32,
                    },
                ],
                crate::kernel::DeclaredResultType::int32(),
            ),
        );
        call.cast_operand(MachineIntegerType::Int64)
            .shared_operand()
            .expect("retained cast root")
            .clone()
    })
}

#[test]
fn exact_producer_fingerprints_do_not_depend_on_allocation_addresses() {
    let first = {
        let _session = crate::kernel::VerificationSession::enter();
        widened_exact_mixed_call_roots()
    };
    // The first session's producers stay alive, so the second session's
    // producers are new allocations at other addresses.
    let _session = crate::kernel::VerificationSession::enter();
    let second = widened_exact_mixed_call_roots();
    let producer = |root: &KernelTerm| {
        let (_, _, _, MachineOperandView::Shared(operand)) = MachineOperandView::Shared(root)
            .cast()
            .expect("retained cast")
        else {
            panic!("retained cast operand");
        };
        // A Click call operand is its call root, read under its own spelling.
        assert!(
            matches!(operand.node(), KernelTermNode::Call { .. }),
            "mixed call observation root"
        );
        let KernelType::Program(operand_type) = operand.ty() else {
            panic!("mixed call observation type");
        };
        let observation = SharedMachineIntegerTerm::from_shared(
            MachineIntegerType::from_program_type(*operand_type).unwrap(),
            operand.clone(),
        )
        .expect("mixed call observation");
        observation
            .captured_machine_application()
            .unwrap()
            .payload_id()
    };
    assert_ne!(producer(&first[0]), producer(&second[0]));
    assert_ne!(first[0], second[0]);
    assert_eq!(
        first.each_ref().map(KernelTerm::fingerprint),
        second.each_ref().map(KernelTerm::fingerprint),
        "a fingerprint depends on content and creation order, never on an address"
    );
}

#[test]
fn cast_of_equal_mixed_calls_keeps_each_written_array_read() {
    let _session = crate::kernel::VerificationSession::enter();
    let format = MachineIntegerType::Int32;
    let destination = MachineIntegerType::Int64;
    let point = ProgramPoint::starting_at(&SymbolicMemory::new());
    let address = Address::symbolic(Variable(995_804));
    let make = |at| {
        SharedMachineIntegerTerm::from_click_application(
            format,
            SharedPureApplication::intern_carried(
                "cast_observed_array_element".into(),
                vec![
                    PureFunctionArgument::Integer(IntegerTerm::constant_i64(4).into()),
                    PureFunctionArgument::ArrayRef {
                        point: Some(at),
                        pointer: ProgramValue::Pointer(Pointer::new(
                            address.clone(),
                            ProgramType::Int32Pointer,
                        )),
                        element_type: ProgramType::Int32,
                    },
                ],
                crate::kernel::DeclaredResultType::int32(),
            ),
        )
    };
    let points = [
        point.clone().for_exact_read(),
        point.for_indexed_cell_read(),
    ];
    let calls = points.each_ref().map(|point| make(point.clone()));
    assert_eq!(calls[0], calls[1]);
    let exports = KernelTermExport::machine_export_count();
    let casts = calls.each_ref().map(|call| call.cast_operand(destination));
    let numeric = casts.each_ref().map(|cast| {
        let root = cast.shared_operand().expect("retained cast root");
        SharedMachineIntegerTerm::observe_shared(destination, root.clone()).unwrap()
    });
    assert_eq!(numeric[0], numeric[1]);
    for ((call, cast), point) in calls.iter().zip(&casts).zip(&points) {
        let (_, from, to, MachineOperandView::Shared(operand)) =
            cast.operand_view().cast().unwrap()
        else {
            panic!("retained cast");
        };
        assert_eq!((from, to), (format, destination));
        // A Click call operand is its call root, read under its own spelling.
        assert!(
            matches!(operand.node(), KernelTermNode::Call { .. }),
            "mixed call observation root"
        );
        let KernelType::Program(operand_type) = operand.ty() else {
            panic!("mixed call observation type");
        };
        let observation = SharedMachineIntegerTerm::from_shared(
            MachineIntegerType::from_program_type(*operand_type).unwrap(),
            operand.clone(),
        )
        .expect("mixed call observation");
        let producer = observation.captured_machine_application().unwrap();
        assert!(std::ptr::eq(
            producer,
            call.captured_machine_application().unwrap()
        ));
        assert_eq!(producer.name(), "cast_observed_array_element");
        let PureFunctionArgument::ArrayRef {
            point: Some(selected),
            pointer: ProgramValue::Pointer(pointer),
            element_type,
        } = producer.argument(1)
        else {
            panic!("selected array descriptor");
        };
        assert!(selected.written_read_key() == point.written_read_key());
        assert_eq!(pointer.address(), &address);
        assert_eq!(*element_type, ProgramType::Int32);
        assert!(!producer.has_native_call_output());
    }
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    drop(calls);
    for (cast, point) in casts.iter().zip(&points) {
        let (_, _, _, MachineOperandView::Shared(call)) =
            MachineOperandView::Shared(cast.written_producer())
                .cast()
                .unwrap()
        else {
            panic!("written widening cast")
        };
        let arguments = selected_call_arguments(call, "cast_observed_array_element");
        let PureFunctionArgument::ArrayRef {
            point: Some(selected),
            ..
        } = &arguments[1]
        else {
            panic!("written array descriptor");
        };
        assert!(selected.written_read_key() == point.written_read_key());
    }
}

#[test]
fn machine_call_roots_preserve_types_arguments_and_selected_payloads() {
    let _session = crate::kernel::VerificationSession::enter();
    let input = KernelTerm::variable(KernelType::Program(ProgramType::UInt32), Variable(995800));
    let native = SharedPureApplication::intern_fixture(
        "f".into(),
        vec![PureFunctionArgument::Value(ProgramValue::UInt32(
            retained_uint32(uint32_var(Variable(995800))),
        ))],
    );
    let retained = SharedPureApplication::intern_fixture(
        "f".into(),
        vec![PureFunctionArgument::from(
            SharedMachineIntegerTerm::from_shared(MachineIntegerType::UInt32, input.clone())
                .unwrap(),
        )],
    );
    let mut roots = Vec::new();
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
        let exports = KernelTermExport::machine_export_count();
        let root = KernelTermImport::default().machine_call(format, &native);
        assert_eq!(
            root,
            KernelTermImport::default().machine_call(format, &retained)
        );
        assert_eq!(root.ty(), &KernelType::Program(format.program_type()));
        assert_eq!(root.children(), std::slice::from_ref(&input));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(selected_call_arguments(&root, "f"), native.arguments());
        assert!(root.is_shared_machine_operand());
        roots.push(root);
    }
    for (i, a) in roots.iter().enumerate() {
        for b in &roots[i + 1..] {
            assert_ne!(a, b);
        }
    }
    let other = SharedPureApplication::intern_fixture("g".into(), native.arguments().to_vec());
    assert_ne!(
        roots[4],
        KernelTermImport::default().machine_call(MachineIntegerType::Int32, &other)
    );
}

#[test]
fn mixed_call_construction_reuses_retained_match_arguments() {
    let _session = crate::kernel::VerificationSession::enter();
    let result = MachineIntegerType::Int32;
    for format in [
        MachineIntegerType::Int32,
        MachineIntegerType::Int128,
        MachineIntegerType::UInt128,
    ] {
        let scrutinee = KernelMatch::test_scrutinee(vec![]);
        let matched = KernelMatch::test_arm(
            KernelTermImport::default().algebraic(&scrutinee),
            vec![],
            Default::default(),
            machine_variable(format, Variable(996_108)),
        )
        .into_term();
        let first = match format {
            MachineIntegerType::Int32 => {
                ProgramValue::Int32(crate::kernel::RetainedInt32::from_match_root(matched).unwrap())
            }
            MachineIntegerType::Int128 => ProgramValue::Int128(
                crate::kernel::RetainedInt128::from_match_root(matched).unwrap(),
            ),
            MachineIntegerType::UInt128 => ProgramValue::UInt128(
                crate::kernel::RetainedUInt128::from_match_root(matched).unwrap(),
            ),
            _ => unreachable!(),
        };
        let arguments = vec![
            PureFunctionArgument::from(first.clone()),
            PureFunctionArgument::Integer(IntegerTerm::constant_i64(7).into()),
        ];
        let application = SharedPureApplication::slot_fixture(
            "use_match".into(),
            &[
                crate::kernel::ApplicationSlot::scalar_fixture(first),
                crate::kernel::ApplicationSlot::new(arguments[1].clone()),
            ],
        );
        let producer = application
            .written_machine_argument(0)
            .unwrap()
            .root()
            .unwrap();
        let before = (
            KernelTermExport::machine_export_count(),
            KernelMatch::scalar_output_count(),
        );
        let normal = KernelTermImport::default().machine_call(result, &application);
        let exact = KernelTermImport::for_exact_field_inputs().machine_call(result, &application);
        assert_eq!(normal.children()[0], *producer);
        assert_eq!(exact.children()[0], *producer);
        assert!(!application.has_native_call_output());
        assert_eq!(
            (
                KernelTermExport::machine_export_count(),
                KernelMatch::scalar_output_count()
            ),
            before
        );
        for call in [normal, exact] {
            assert_eq!(selected_call_arguments(&call, "use_match"), arguments);
        }
    }
}

#[test]
fn mixed_call_construction_borrows_boxed_word_call_producers() {
    let _session = crate::kernel::VerificationSession::enter();
    let result = MachineIntegerType::UInt64;
    let snapshot = ProgramPoint::starting_at(&SymbolicMemory::new()).for_exact_read();
    let cell = Address::symbolic(Variable(996_109));
    let slot = |root| WrittenWordSlot::rewritten_argument(root).unwrap();
    let source = || {
        slot(read_root(
            MachineIntegerType::UInt16,
            snapshot.clone(),
            cell.clone(),
            LoadKind::UInt16,
        ))
    };
    let bare = Variable(996_110);
    let nested =
        WrittenWordSlot::untyped_call("unsized_child".into(), [slot(int32_var(bare)), source()]);
    let literal = slot(machine_literal(MachineIntegerType::UInt16, 6));
    for (words, has_unsized_child) in [(vec![literal], false), (vec![nested, source()], true)] {
        let root = KernelTerm::written_word_call(
            MachineIntegerType::Int32,
            "boxed_word_call".into(),
            words,
        );
        let word =
            ProgramValue::Int32(crate::kernel::RetainedInt32::from_built_root(&root).unwrap());
        let first = word;
        let arguments = vec![
            PureFunctionArgument::from(first.clone()),
            PureFunctionArgument::Integer(IntegerTerm::constant_i64(7).into()),
        ];
        let application = SharedPureApplication::slot_fixture(
            "mixed_caller".into(),
            &[
                crate::kernel::ApplicationSlot::scalar_fixture(first),
                crate::kernel::ApplicationSlot::new(arguments[1].clone()),
            ],
        );
        let producer = application
            .written_machine_argument(0)
            .unwrap()
            .root()
            .unwrap();
        let exports = KernelTermExport::machine_export_count();
        let normal = KernelTermImport::default().machine_call(result, &application);
        let exact = KernelTermImport::for_exact_field_inputs().machine_call(result, &application);
        for call in [&normal, &exact] {
            let arg = &call.children()[0];
            assert_eq!(arg, producer);
            assert_eq!(arg.ty(), &KernelType::Program(ProgramType::Int32));
            let (name, slots) = MachineOperandView::Shared(arg).word_call().unwrap();
            assert_eq!(name, "boxed_word_call");
            if has_unsized_child {
                let (carrier, selected) = slots.argument(1).unwrap();
                assert_eq!(carrier, None);
                let (point, address, kind) = selected.written_read_point().unwrap();
                assert!(point.written_read_key() == snapshot.written_read_key());
                assert_eq!((address, kind), (cell.clone(), LoadKind::UInt16));
                let (format, nested_name, children) = slots.nested_call(0).unwrap();
                assert_eq!((format, nested_name), (None, "unsized_child"));
                let (format, variable) = children.argument(0).unwrap();
                assert_eq!((format, variable.variable()), (None, Some(&bare)));
                let MachineCallWords::Written(written) = &slots else {
                    panic!("written slots of the unsized child");
                };
                let WrittenWordSlot::Call(nested) = &written[0] else {
                    panic!("unsized child call");
                };
                let (_, [_, WrittenWordSlot::Read(_, read_output)]) = nested.parts() else {
                    panic!("bare argument and a read sibling");
                };
                assert!(!nested.has_native_output());
                assert!(read_output.get().is_none());
            } else {
                let (format, argument) = slots.argument(0).unwrap();
                assert_eq!(format, Some(MachineIntegerType::UInt16));
                assert_eq!(
                    argument.written_literal_bits(),
                    Some((MachineIntegerType::UInt16, 6))
                );
            }
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!application.has_native_call_output());
        assert!(!application.has_written_scalar_argument_output(0));
        for call in [normal, exact] {
            assert_eq!(
                selected_call_arguments(&call, application.name()),
                arguments
            );
        }
    }
}

#[test]
fn machine_call_roots_preserve_opaque_producer_payloads() {
    let _session = crate::kernel::VerificationSession::enter();
    let pointer = Pointer::new(
        Address::symbolic(Variable(995801)),
        ProgramType::VoidPointer,
    );
    let application = SharedPureApplication::intern_fixture(
        "pointer_arg".into(),
        vec![PureFunctionArgument::from(ProgramValue::Pointer(
            pointer.clone(),
        ))],
    );
    let format = MachineIntegerType::Int32;
    let root = KernelTermImport::default().machine_call(format, &application);
    assert_eq!(
        root,
        KernelTermImport::default().machine_call(format, &application)
    );
    let class = crate::kernel::effective_type::CAccessClass::Scalar(
        crate::kernel::effective_type::CScalarClass::Long,
    );
    let second = SharedPureApplication::intern_fixture(
        application.name().into(),
        vec![PureFunctionArgument::from(ProgramValue::Pointer(
            pointer
                .clone()
                .with_declared_object_class(Some(class.clone())),
        ))],
    );
    assert_eq!(application, second, "semantic identity");
    assert_ne!(
        root,
        KernelTermImport::default().machine_call(format, &second),
        "distinct exact producer payloads"
    );
    let second_root = KernelTermImport::default().machine_call(format, &second);
    for (call, producer) in [(&root, &application), (&second_root, &second)] {
        assert_eq!(
            call.captured_machine_application().unwrap().payload_id(),
            producer.payload_id()
        );
        assert!(!producer.has_native_call_output());
    }
    for (call, expected) in [(&root, None), (&second_root, Some(class))] {
        let arguments = selected_call_arguments(call, "pointer_arg");
        let PureFunctionArgument::Value(ProgramValue::Pointer(pointer)) = &arguments[0] else {
            panic!()
        };
        assert_eq!(pointer.object_class(), expected);
    }
    drop(application);
    let arguments = selected_call_arguments(&root, "pointer_arg");
    assert_eq!(
        arguments,
        vec![PureFunctionArgument::from(ProgramValue::Pointer(pointer))]
    );
}

#[test]
fn machine_call_argument_order_and_read_states_remain_distinct() {
    let _session = crate::kernel::VerificationSession::enter();
    let pointer = Address::symbolic(Variable(995802));
    let before = crate::kernel::intern_memory(SymbolicMemory::new());
    let after = crate::kernel::intern_memory(
        SymbolicMemory::new().store(pointer.clone(), int32_literal_value(7)),
    );
    let exports = KernelTermExport::machine_export_count();
    let roots = [before, after].map(|memory| {
        let point = ProgramPoint::at(&memory);
        let read = int32_read_value(point.clone(), pointer.clone());
        let application = SharedPureApplication::slot_fixture(
            "read_arg".into(),
            &[crate::kernel::ApplicationSlot::scalar_fixture(read)],
        );
        let exact = KernelTermImport::for_exact_field_inputs()
            .machine_call(MachineIntegerType::Int32, &application);
        let common =
            KernelTermImport::default().machine_call(MachineIntegerType::Int32, &application);
        assert_eq!(common, exact);
        let (at, cell, kind) = MachineOperandView::Shared(&exact.children()[0])
            .written_read_point()
            .expect("retained read argument");
        assert!(at.written_read_key() == point.written_read_key());
        assert_eq!((cell, kind), (pointer.clone(), LoadKind::Int32));
        assert!(!application.has_written_scalar_argument_output(0));
        assert!(!application.has_native_call_output());
        exact
    });
    assert_ne!(roots[0], roots[1]);
    assert_eq!(KernelTermExport::machine_export_count(), exports);

    let args = [1u32, 2].map(|x| PureFunctionArgument::from(int32_literal_value(x)));
    let a = SharedPureApplication::intern_fixture("ordered".into(), args.to_vec());
    let b =
        SharedPureApplication::intern_fixture("ordered".into(), args.into_iter().rev().collect());
    assert_ne!(
        KernelTermImport::default().machine_call(MachineIntegerType::Int32, &a),
        KernelTermImport::default().machine_call(MachineIntegerType::Int32, &b)
    );
}

mod scaling_tests {
    include!("../../../scaling_tests/kernel/primitives/kernel_term_machine_calls.rs");
}

#[test]
fn typed_mixed_call_identity_preserves_boolean_arguments_and_selected_reads() {
    use crate::kernel::RetainedBool;
    let _session = crate::kernel::VerificationSession::enter();
    let variable = Variable(995_821);
    let point = ProgramPoint::starting_at(&SymbolicMemory::new());
    let address = Address::symbolic(Variable(995_822));
    let read = KernelMemoryRead::at(point, &address).written_read(LoadKind::Bits64);
    let root = KernelTerm::owned_imported_scalar(
        ProgramType::UInt64,
        WrittenWordSlot::Read(read.clone(), Default::default()),
    );
    let KernelTermNode::ImportedScalar(input) = root.node() else {
        unreachable!()
    };
    let raw = KernelTerm::variable(KernelType::Program(ProgramType::Bool), variable);
    let expected = SharedPureApplication::identity_for(
        "read_guard",
        &[
            PureFunctionArgument::from(ProgramValue::Bool(RetainedBool::literal(true))),
            PureFunctionArgument::from(ProgramValue::Bool(RetainedBool::byte_variable(variable))),
            PureFunctionArgument::Value(ProgramValue::UInt64(
                crate::kernel::RetainedUInt64::from_read(read).unwrap(),
            )),
        ],
    );
    let exports = KernelTermExport::machine_export_count();
    for truth in [true, false] {
        let guard = KernelTerm::boolean_literal(truth);
        let call = KernelTerm::fixture_call(
            KernelType::Program(ProgramType::Int32),
            "read_guard".into(),
            vec![guard.clone(), raw.clone(), root.clone()],
        );
        let identity = call.machine_call_identity().unwrap();
        assert_eq!(identity == expected, truth);
        assert!(!guard.has_cached_native_argument());
        assert!(!call.has_cached_machine_leaf());
    }
    assert!(!raw.has_cached_native_argument());
    assert!(!input.has_cached_exact_read_argument());
    assert!(!root.has_exported_machine_leaf());
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

#[test]
fn common_call_numeric_identity_preserves_supplied_arguments_at_every_width() {
    let _session = crate::kernel::VerificationSession::enter();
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
        let expected = PureFunctionArgument::Value(ProgramValue::UInt32(retained_uint32(
            uint32_var(Variable(995820)),
        )));
        let application =
            SharedPureApplication::intern_fixture("numeric_call".into(), vec![expected.clone()]);
        let root = KernelTermImport::default().machine_call(format, &application);
        let exports = KernelTermExport::machine_export_count();
        let observed = SharedMachineIntegerTerm::observe_shared(format, root.clone()).unwrap();
        let supplied =
            SharedMachineIntegerTerm::from_click_application(format, application.clone());
        assert_eq!(observed, supplied);
        assert_eq!(observed.ty(), format);
        assert_eq!(observed.shared_operand(), Some(&root));
        assert_eq!(application.arity(), 1);
        assert_eq!(application.argument(0), &expected);
        assert_eq!(
            selected_call_arguments(&root, application.name()),
            [expected]
        );
        assert!(!application.has_native_call_output());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[test]
fn native_call_import_before_shared_production_keeps_argument_handles() {
    for warm in [false, true] {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let argument = int32_binary(
            crate::kernel::MachineBinaryOp::Add,
            int32_var(Variable(995942)),
            int32_literal(1),
        );
        let application = SharedPureApplication::slot_fixture(
            "native_then_shared".into(),
            &[crate::kernel::ApplicationSlot::scalar_fixture(int32_value(
                argument,
            ))],
        );
        let imported = KernelTermImport::default().machine_call(format, &application);
        if warm {
            let identity = imported.machine_call_identity().unwrap();
            assert_eq!(identity, application.identity());
            let arguments = KernelTermExport::default().machine_call_arguments(imported.children());
            assert!(matches!(
                arguments.as_slice(),
                [PureFunctionArgument::SharedMachine(_)]
            ));
        }
        let child = imported.children()[0].clone();
        let retained = SharedPureApplication::intern_fixture(
            application.name().into(),
            vec![PureFunctionArgument::from(
                SharedMachineIntegerTerm::from_shared(format, child.clone()).unwrap(),
            )],
        );
        let exports = KernelTermExport::machine_export_count();
        let produced = KernelTermImport::default().machine_call(format, &retained);
        assert_eq!(imported, produced);
        let producer = produced.captured_machine_application().unwrap();
        assert_eq!(producer.payload_id(), retained.payload_id());
        let PureFunctionArgument::SharedMachine(argument) = producer.argument(0) else {
            panic!("an earlier input must not materialize a retained prefix");
        };
        assert_eq!(argument.shared_operand(), Some(&child));
        assert!(!producer.has_native_call_output());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[test]
fn call_argument_fingerprints_do_not_depend_on_producer_addresses() {
    let build = || {
        let application = SharedPureApplication::intern_fixture(
            "fingerprinted_argument".into(),
            vec![PureFunctionArgument::Value(ProgramValue::UInt32(
                retained_uint32(uint32_var(Variable(995_806))),
            ))],
        );
        let argument = KernelTerm::written_call_argument(&application, 0);
        (application, argument)
    };
    let first = {
        let _session = crate::kernel::VerificationSession::enter();
        build()
    };
    // The first producer stays alive, so the second is a new allocation.
    let _session = crate::kernel::VerificationSession::enter();
    let second = build();
    assert_ne!(first.0.payload_id(), second.0.payload_id());
    assert_ne!(first.1, second.1, "each producer's argument stays distinct");
    assert_eq!(
        first.1.fingerprint(),
        second.1.fingerprint(),
        "a fingerprint depends on content and creation order, never on an address"
    );
}

#[test]
fn exact_imports_and_native_descriptors_hash_creation_order_not_addresses() {
    let build = || {
        let slot = WrittenWordSlot::rewritten_argument(int32_var(Variable(995_808))).unwrap();
        let import =
            KernelTerm::exact_scalar_input(ProgramType::Int32, WrittenWordInput::Word(slot));
        let descriptor = KernelTerm::native_descriptor(PureFunctionArgument::Integer(
            IntegerTerm::constant_i64(7).into(),
        ));
        (import, descriptor)
    };
    let first = {
        let _session = crate::kernel::VerificationSession::enter();
        build()
    };
    // The first session's inputs stay alive, so the second session's inputs
    // are new allocations at other addresses.
    let _session = crate::kernel::VerificationSession::enter();
    let second = build();
    assert!(matches!(first.0.node(), KernelTermNode::ImportedScalar(_)));
    assert!(matches!(
        first.1.node(),
        KernelTermNode::NativeDescriptor(_)
    ));
    assert_ne!(first.0, second.0, "each exact import stays distinct");
    assert_ne!(first.1, second.1, "each descriptor stays distinct");
    assert_eq!(
        [first.0.fingerprint(), first.1.fingerprint()],
        [second.0.fingerprint(), second.1.fingerprint()],
        "a fingerprint depends on content and creation order, never on an address"
    );
}

#[test]
fn held_count_fingerprints_follow_creation_order_not_addresses() {
    let build = || {
        let application = SharedPureApplication::intern_fixture(
            "fingerprinted_count".into(),
            vec![PureFunctionArgument::Integer(
                IntegerTerm::constant_i64(3).into(),
            )],
        );
        let count = KernelTerm::application_count(&application);
        let fingerprint =
            crate::kernel::primitives::memory_state::held_kernel_term_fingerprint(&count)
                .expect("count fingerprint");
        (application, fingerprint)
    };
    let first = {
        let _session = crate::kernel::VerificationSession::enter();
        build()
    };
    // The first producer stays alive, so the second is a new allocation.
    let _session = crate::kernel::VerificationSession::enter();
    let second = build();
    assert_ne!(first.0.payload_id(), second.0.payload_id());
    assert_eq!(
        first.1, second.1,
        "a held count's bucket depends on creation order, never on an address"
    );
}

#[test]
fn pointer_value_fingerprints_follow_creation_order_not_addresses() {
    let build = || {
        let pointer = Pointer::new(
            Address::symbolic(Variable(995_809)),
            ProgramType::Int32Pointer,
        );
        KernelTerm::shared_pointer_value(pointer.into_shared())
    };
    let first = {
        let _session = crate::kernel::VerificationSession::enter();
        build()
    };
    // The first pointer stays alive, so the second is a new allocation.
    let _session = crate::kernel::VerificationSession::enter();
    let second = build();
    assert!(matches!(first.node(), KernelTermNode::Pointer(_)));
    assert_ne!(first, second, "each pointer value stays distinct");
    assert_eq!(
        first.fingerprint(),
        second.fingerprint(),
        "a pointer value's fingerprint depends on creation order, never on an address"
    );
}

#[test]
fn load_based_read_hashes_follow_load_ids_not_addresses() {
    use std::hash::{Hash, Hasher};
    let build = || {
        let point = ProgramPoint::starting_at(&SymbolicMemory::new()).for_exact_read();
        let load = Load::at(point.clone(), &Address::symbolic(Variable(995_810)));
        let read = KernelMemoryRead::at(point, &load.address());
        // The read's hash less its point's key: a legacy point's key holds
        // its arena's token, which counts sessions, not addresses.
        let (_, address) = read.parts();
        let mut hasher = std::collections::hash_map::DefaultHasher::new();
        address.hash(&mut hasher);
        address.atom().hash_block_payload(&mut hasher);
        (load, hasher.finish())
    };
    let first = {
        let _session = crate::kernel::VerificationSession::enter();
        build()
    };
    // The first load stays alive, so the second is a new allocation.
    let _session = crate::kernel::VerificationSession::enter();
    let second = build();
    assert_ne!(first.0.payload_id(), second.0.payload_id());
    assert_eq!(
        first.1, second.1,
        "a load-based read's address hashes its load's id, never an address"
    );
}

/// Click call roots over the exact and indexed selections of one array
/// argument, and a written scalar read, built in the current session.
fn session_built_read_roots() -> [KernelTerm; 3] {
    let point = ProgramPoint::starting_at(&SymbolicMemory::new());
    let address = Address::symbolic(Variable(995_806));
    let [exact, indexed] = [
        point.clone().for_exact_read(),
        point.clone().for_indexed_cell_read(),
    ]
    .map(|at| {
        let application = SharedPureApplication::intern_carried(
            "session_fingerprinted_element".into(),
            vec![
                PureFunctionArgument::Integer(IntegerTerm::constant_i64(4).into()),
                PureFunctionArgument::ArrayRef {
                    point: Some(at),
                    pointer: ProgramValue::Pointer(Pointer::new(
                        address.clone(),
                        ProgramType::Int32Pointer,
                    )),
                    element_type: ProgramType::Int32,
                },
            ],
            crate::kernel::DeclaredResultType::int32(),
        );
        KernelTermImport::default().machine_call(MachineIntegerType::Int32, &application)
    });
    let load = KernelTerm::scalar_read_descriptor(
        MachineIntegerType::Int32,
        &ProgramPoint::at(&crate::kernel::intern_memory(SymbolicMemory::new())),
        &Address::symbolic(Variable(995_807)),
        LoadKind::Int32,
    )
    .expect("written scalar read");
    assert!(matches!(load.node(), KernelTermNode::MemoryLoad { .. }));
    [exact, indexed, load]
}

/// 50 Click call roots that share nothing with [`session_built_read_roots`].
fn unrelated_call_roots() -> Vec<KernelTerm> {
    (0..50)
        .map(|index| {
            KernelTermImport::default().machine_call(
                MachineIntegerType::Int32,
                &SharedPureApplication::intern_carried(
                    format!("unrelated_{index}"),
                    vec![PureFunctionArgument::Integer(
                        IntegerTerm::constant_i64(index).into(),
                    )],
                    crate::kernel::DeclaredResultType::int32(),
                ),
            )
        })
        .collect()
}

#[test]
fn read_root_fingerprints_do_not_depend_on_earlier_sessions() {
    let fingerprints = |roots: &[KernelTerm; 3]| roots.each_ref().map(KernelTerm::fingerprint);
    let first = {
        let _session = crate::kernel::VerificationSession::enter();
        session_built_read_roots()
    };
    assert!(matches!(first[0].node(), KernelTermNode::Call { .. }));
    // The same construction in a later session, while the first session's
    // roots stay alive.
    let second = {
        let _session = crate::kernel::VerificationSession::enter();
        session_built_read_roots()
    };
    assert_eq!(
        fingerprints(&first),
        fingerprints(&second),
        "a fingerprint depends on content and creation order, never on an earlier session"
    );
    // A session that built unrelated roots advances every arena token.
    let _unrelated = {
        let _session = crate::kernel::VerificationSession::enter();
        unrelated_call_roots()
    };
    let _session = crate::kernel::VerificationSession::enter();
    assert_eq!(
        fingerprints(&first),
        fingerprints(&session_built_read_roots())
    );
    // A written read hashes no creation number, so unrelated roots built
    // earlier in its own session leave its fingerprint unchanged.
    let _keep = unrelated_call_roots();
    assert_eq!(
        session_built_read_roots()[2].fingerprint(),
        first[2].fingerprint()
    );
}

#[test]
fn algebraic_call_arguments_keep_their_root_until_a_reader_asks() {
    use std::hash::{BuildHasher, BuildHasherDefault, DefaultHasher};
    let _session = crate::kernel::VerificationSession::enter();
    let written = AlgebraicTerm {
        algebraic_type: AlgebraicType::parameter("CallInput".into()),
        node: AlgebraicTermNode::Variable(Variable(995_901)),
    };
    let root = KernelTermImport::for_exact_field_inputs().algebraic(&written);
    let before = crate::omt_census::conversion_count();
    let arguments = KernelTermExport::default().machine_call_arguments(std::slice::from_ref(&root));
    assert_eq!(crate::omt_census::conversion_count(), before);
    let [PureFunctionArgument::Algebraic(argument)] = arguments.as_slice() else {
        panic!("an algebraic argument: {arguments:?}");
    };
    assert_eq!(argument.root(), Some(&root));
    // A reader's export is the old form the eager export built, and the
    // argument is the same argument for equality, order and hashing.
    let eager = PureFunctionArgument::algebraic(written.clone());
    assert_eq!(argument.old_form(), &written);
    assert_eq!(arguments[0], eager);
    assert_eq!(arguments[0].cmp(&eager), std::cmp::Ordering::Equal);
    let hasher = BuildHasherDefault::<DefaultHasher>::default();
    assert_eq!(hasher.hash_one(&arguments[0]), hasher.hash_one(&eager));
}

fn keyed_maybe_type() -> AlgebraicType {
    let arguments = vec![AlgebraicValueType::Program(ProgramType::Int32)];
    let variants: std::sync::Arc<[AlgebraicVariantType]> = vec![
        AlgebraicVariantType {
            name: "None".to_string(),
            fields: Vec::new(),
        },
        AlgebraicVariantType {
            name: "Some".to_string(),
            fields: vec![AlgebraicValueType::Program(ProgramType::Int32)],
        },
    ]
    .into();
    let value_type = AlgebraicValueType::Algebraic {
        name: "Maybe".to_string(),
        arguments: arguments.clone(),
    };
    AlgebraicType {
        rigid: false,
        name: "Maybe".to_string(),
        arguments,
        variants: variants.clone(),
        schemas: std::sync::Arc::new(AlgebraicSchemas::new(std::collections::BTreeMap::from([(
            value_type, variants,
        )]))),
    }
}

#[test]
fn root_formed_algebraic_arguments_compare_and_hash_by_key_without_export() {
    use std::hash::{BuildHasher, BuildHasherDefault, DefaultHasher};
    let _session = crate::kernel::VerificationSession::enter();
    let ty = keyed_maybe_type();
    let constructor = |variant: &str, fields| AlgebraicTerm {
        algebraic_type: ty.clone(),
        node: AlgebraicTermNode::Constructor {
            variant: variant.into(),
            fields,
        },
    };
    let payload = |id| AlgebraicValue::Program(int32_variable_value(id));
    // Variables, a nullary constructor, and constructors over distinct
    // payloads: every pair is either the same term or a different one.
    let terms = [
        AlgebraicTerm {
            algebraic_type: ty.clone(),
            node: AlgebraicTermNode::Variable(Variable(995_911)),
        },
        AlgebraicTerm {
            algebraic_type: ty.clone(),
            node: AlgebraicTermNode::Variable(Variable(995_912)),
        },
        constructor("None", Vec::new()),
        constructor("Some", vec![payload(995_913)]),
        constructor("Some", vec![payload(995_914)]),
    ];
    let import = |term: &AlgebraicTerm| KernelTermImport::for_exact_field_inputs().algebraic(term);
    let formed = terms
        .each_ref()
        .map(|term| AlgebraicArgument::from_root(import(term)));
    let old = terms
        .each_ref()
        .map(|term| AlgebraicArgument::from(term.clone()));
    let hasher = BuildHasherDefault::<DefaultHasher>::default();
    let hash = |argument: &AlgebraicArgument| hasher.hash_one(argument);
    let before = crate::omt_census::conversion_count();
    for i in 0..terms.len() {
        for j in 0..terms.len() {
            let same = i == j;
            // Every pairing compares by key and agrees with the native
            // equality and order, and equal arguments hash alike.
            let pairs = [
                (&old[i], &old[j]),
                (&old[i], &formed[j]),
                (&formed[i], &old[j]),
                (&formed[i], &formed[j]),
            ];
            let native = terms[i].cmp(&terms[j]);
            for (left, right) in pairs {
                assert_eq!(left == right, same, "{i} {j}");
                assert_eq!(left.cmp(right), native, "{i} {j}");
                if same {
                    assert_eq!(hash(left), hash(right), "{i}");
                }
            }
        }
    }
    // Only old-formed sides read an old form; no root was exported.
    assert_eq!(crate::omt_census::conversion_count(), before);
    assert!(
        formed
            .iter()
            .all(|argument| argument.0.old_form.get().is_none())
    );
}

#[test]
fn root_formed_algebraic_variable_arguments_read_their_variable_without_export() {
    let _session = crate::kernel::VerificationSession::enter();
    let ty = keyed_maybe_type();
    let variable = AlgebraicTerm {
        algebraic_type: ty.clone(),
        node: AlgebraicTermNode::Variable(Variable(995_921)),
    };
    let nothing = AlgebraicTerm {
        algebraic_type: ty.clone(),
        node: AlgebraicTermNode::Constructor {
            variant: "None".into(),
            fields: Vec::new(),
        },
    };
    let import = |term: &AlgebraicTerm| KernelTermImport::for_exact_field_inputs().algebraic(term);
    let formed_variable = AlgebraicArgument::from_root(import(&variable));
    let formed_nothing = AlgebraicArgument::from_root(import(&nothing));
    let before = crate::omt_census::conversion_count();
    assert_eq!(
        formed_variable.variable(),
        Some((ty.clone(), Variable(995_921)))
    );
    assert_eq!(formed_nothing.variable(), None);
    assert_eq!(crate::omt_census::conversion_count(), before);
    assert!(formed_variable.0.old_form.get().is_none());
    assert!(formed_nothing.0.old_form.get().is_none());
    // An old-formed argument reads the same answer from its old form.
    assert_eq!(
        AlgebraicArgument::from(variable).variable(),
        Some((ty, Variable(995_921)))
    );
    assert_eq!(AlgebraicArgument::from(nothing).variable(), None);
}

/// A root-formed algebraic call argument imports as its own root and gives
/// its connection variables from that root, as its old form does, without
/// exporting the argument.
#[test]
fn root_formed_algebraic_call_arguments_import_and_connect_without_export() {
    let _session = crate::kernel::VerificationSession::enter();
    let ty = keyed_maybe_type();
    let variable = AlgebraicTerm {
        algebraic_type: ty,
        node: AlgebraicTermNode::Variable(Variable(995_931)),
    };
    let condition = |argument: AlgebraicArgument| {
        let call = click_call(
            "maybe_tag",
            vec![PureFunctionArgument::Algebraic(argument)],
            crate::kernel::DeclaredResultType::int32(),
        );
        Proposition::condition_is(
            StoredConditionTerm::machine_compare(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                [view(&call), view(&int32_literal(0))],
            ),
            true,
        )
    };
    let connected = |proposition: &Proposition| {
        let mut variables = BTreeSet::new();
        crate::kernel::reasoning::variable_collection::collect_proposition_connection_variables(
            proposition,
            &mut variables,
        );
        variables
    };
    let root = KernelTermImport::for_exact_field_inputs().algebraic(&variable);
    let formed = AlgebraicArgument::from_root(root.clone());
    let before = crate::omt_census::conversion_count();
    let imported =
        KernelTermImport::default().argument(&PureFunctionArgument::Algebraic(formed.clone()));
    assert_eq!(imported.id(), root.id());
    let from_root = connected(&condition(formed.clone()));
    assert_eq!(crate::omt_census::conversion_count(), before);
    assert!(formed.0.old_form.get().is_none());
    assert!(from_root.contains(&Variable(995_931)));
    assert_eq!(
        from_root,
        connected(&condition(AlgebraicArgument::from(variable)))
    );
}

#[test]
fn calls_differing_only_in_declared_object_class_share_one_identity_and_keep_each_class() {
    use crate::kernel::effective_type::{CAccessClass, CScalarClass};
    let _session = crate::kernel::VerificationSession::enter();
    let calls = [None, Some(CAccessClass::Scalar(CScalarClass::Int))].map(|class| {
        let pointer = Pointer::new(
            Address::symbolic(Variable(995_808)),
            ProgramType::Int32Pointer,
        )
        .with_declared_object_class(class);
        SharedMachineIntegerTerm::from_click_application(
            MachineIntegerType::Int32,
            SharedPureApplication::intern_carried(
                "classed_pointer_call".into(),
                vec![PureFunctionArgument::from(ProgramValue::Pointer(pointer))],
                crate::kernel::DeclaredResultType::int32(),
            ),
        )
    });
    // Declaration metadata is payload, not identity, as in native equality.
    assert_eq!(calls[0].id(), calls[1].id());
    let classes = calls.each_ref().map(|call| {
        let PureFunctionArgument::Value(ProgramValue::Pointer(pointer)) = call
            .captured_machine_application()
            .expect("call producer")
            .argument(0)
        else {
            panic!("pointer argument");
        };
        pointer.object_class()
    });
    assert_eq!(
        classes,
        [None, Some(CAccessClass::Scalar(CScalarClass::Int))],
        "each producer keeps its own declared class"
    );
}

/// A word call whose argument has no machine format imports to one root,
/// the written call root storage holds for it, and a fact over the written
/// call names that root.
#[test]
fn an_unsized_argument_call_imports_to_its_one_written_call_root() {
    use crate::kernel::equality_graph::EqualityGraph;

    let _session = crate::kernel::VerificationSession::enter();
    let format = MachineIntegerType::UInt64;
    let variable = Variable(997_812);
    let slot = || WrittenWordSlot::rewritten_argument(int32_var(variable)).unwrap();
    let exports = KernelTermExport::machine_export_count();
    let build =
        || KernelTerm::rebuilt_machine_word_call(format, "opaque_word".into(), vec![slot()]);
    let first = build();
    let second = build();
    let call = KernelTerm::written_word_call(format, "opaque_word".into(), [slot()]);
    assert_eq!(first, second);
    assert_eq!(first, call);
    let (_, args) = view(&first).word_call().unwrap();
    let (carrier, child) = args.argument(0).unwrap();
    assert_eq!(carrier, None);
    assert_eq!(child.variable(), Some(&variable));
    let seven = KernelTerm::machine_word(format, 7);
    let mut graph = EqualityGraph::default();
    graph.add_uint64_equality(view(&call), view(&seven));
    assert!(graph.are_uint64_equal(view(&first), view(&seven)));
    assert!(!first.node().written_call_has_native_output());
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}
