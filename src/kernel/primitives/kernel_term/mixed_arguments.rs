//! Mixed call carriers retain expression roots and their exact argument forms.
use super::*;
use crate::kernel::test_terms as roots;

#[test]
fn mixed_call_arguments_import_structurally_and_keep_exact_native_forms() {
    let _session = crate::kernel::VerificationSession::enter();
    let ty = TypeParameterName::intern("MixedArgumentT").algebraic_type();
    let algebraic = AlgebraicTerm {
        algebraic_type: ty.clone(),
        node: AlgebraicTermNode::PureFunctionApplication {
            name: "abstract_seed".into(),
            arguments: vec![PureFunctionArgument::Integer(
                IntegerTerm::Variable(Variable(1008500)).into(),
            )],
        },
    };
    let pointer = Pointer::new(
        Address::symbolic(Variable(1008501)),
        ProgramType::Int32Pointer,
    );
    let arguments = vec![
        PureFunctionArgument::algebraic(algebraic.clone()),
        PureFunctionArgument::from(ProgramValue::Parameter(Box::new(algebraic))),
        PureFunctionArgument::from(ProgramValue::Pointer(pointer.clone())),
        PureFunctionArgument::ArrayRef {
            point: Some(crate::kernel::ProgramPoint::of_memory(
                &SymbolicMemory::new(),
            )),
            pointer: ProgramValue::Pointer(pointer),
            element_type: ProgramType::Int32,
        },
        PureFunctionArgument::from(ProgramValue::bool_constant(true)),
        PureFunctionArgument::from(ProgramValue::Bool(
            crate::kernel::RetainedBool::byte_variable(Variable(1008505)),
        )),
        PureFunctionArgument::from(ProgramValue::of_stored_bool(
            StoredConditionTerm::from_root(KernelTerm::fixture_call(
                KernelType::Bool,
                "mixed_bool".into(),
                vec![],
            ))
            .unwrap(),
        )),
        PureFunctionArgument::from(crate::kernel::float64(KernelTerm::float_call(
            KernelFloatType::Float64,
            "mixed_float".into(),
            vec![(
                KernelFloatType::Float32.written_literal(MachineIntegerType::UInt32, 0x7fc00123),
                None,
            )],
        ))),
    ];
    let mut import = KernelTermImport::default();
    let roots = arguments
        .iter()
        .map(|arg| import.argument(arg))
        .collect::<Vec<_>>();
    assert!(
        roots
            .iter()
            .all(|root| !root.requires_native_argument_input())
    );
    assert_ne!(
        roots[0], roots[1],
        "logical and program algebraic argument forms differ"
    );
    for (root, expected) in roots.iter().zip(&arguments) {
        let actual = KernelTermExport::default().argument(root).unwrap();
        assert_eq!(format!("{actual:?}"), format!("{expected:?}"));
    }
    let application =
        SharedPureApplication::intern_fixture("mixed_result".into(), arguments.clone());
    let integer = import.integer(&IntegerTerm::PureFunctionApplication(application.clone()).into());
    let machine = import.machine_call(MachineIntegerType::Int32, &application);
    let boolean = import.boolean_call(&application);
    for call in [&integer, &machine, &boolean] {
        assert!(
            call.children()
                .iter()
                .all(|root| !root.requires_native_argument_input())
        );
    }
    assert_eq!(
        format!(
            "{:?}",
            KernelTermExport::default()
                .integer(&integer)
                .unwrap()
                .as_ref()
        ),
        format!(
            "{:?}",
            IntegerTerm::PureFunctionApplication(application.clone())
        )
    );
    let KernelTermNode::Call {
        name,
        arguments: inputs,
    } = machine.node()
    else {
        panic!("machine call");
    };
    assert_eq!(name, "mixed_result");
    assert_eq!(machine.declared_result(), application.declared());
    let actual = KernelTermExport::default()
        .machine_call_arguments(inputs)
        .unwrap();
    assert_eq!(format!("{actual:?}"), format!("{arguments:?}"));
    assert!(!machine.has_exported_machine_leaf());
    assert_eq!(
        format!("{:?}", BooleanOperandView::Shared(&boolean)),
        format!("BoolApplication({application:?})")
    );
    let float = KernelTerm::float_call(
        KernelFloatType::Float64,
        "mixed_result".into(),
        roots.into_iter().map(|root| (root, None)).collect(),
    );
    let value = KernelTermExport::float(&float).unwrap();
    let ProgramValue::Float64(retained) = value else {
        panic!("float result")
    };
    assert_eq!(retained.root().id(), float.id());
    let (name, children) = retained.float_view().call().expect("mixed call");
    assert_eq!(name, "mixed_result");
    let exported: Vec<_> = children
        .iter()
        .map(|root| KernelTermExport::default().argument(root).unwrap())
        .collect();
    assert_eq!(format!("{exported:?}"), format!("{arguments:?}"));
}

#[test]
fn noncanonical_boolean_carriers_keep_exact_native_payloads() {
    let _session = crate::kernel::VerificationSession::enter();
    use crate::kernel::{RetainedBool, StoredConditionTerm};
    for value in [
        crate::kernel::test_terms::bool_literal_value(MachineIntegerType::UInt8, 2),
        ProgramValue::Bool(RetainedBool::cast(
            MachineIntegerType::UInt16,
            &StoredConditionTerm::variable(Variable(1008506)),
        )),
        ProgramValue::Bool(RetainedBool::cast(
            MachineIntegerType::UInt8,
            &StoredConditionTerm::constant(true),
        )),
    ] {
        let source = PureFunctionArgument::from(value);
        let root = KernelTermImport::default().argument(&source);
        let Some(crate::kernel::program_argument!(ProgramValue::Bool(retained))) =
            root.written_argument()
        else {
            panic!("exact Boolean argument")
        };
        assert_eq!(
            root.scalar_storage_key(),
            retained.operand_root().scalar_storage_key()
        );
        assert!(!retained.operand_root().has_exported_machine_leaf());
        assert_eq!(
            format!("{:?}", KernelTermExport::default().argument(&root).unwrap()),
            format!("{source:?}")
        );
    }
}

#[test]
fn prepared_call_children_reuse_the_producer_only_in_the_current_session() {
    let application = SharedPureApplication::intern_fixture(
        "session_pointer_argument".into(),
        vec![PureFunctionArgument::from(ProgramValue::Pointer(
            Pointer::new(
                Address::symbolic(Variable(1008515)),
                ProgramType::Int32Pointer,
            ),
        ))],
    );
    // Preparing imports the arguments, which charges; reusing the prepared
    // arguments charges nothing. A written pointer's payload is its own
    // handle, so both sessions read one root; each prepares it itself.
    let prepare = || {
        crate::instrumentation::measure_deterministic_work(|| {
            application.common_argument(0).unwrap()
        })
    };
    let first = {
        let _session = crate::kernel::VerificationSession::enter();
        let (first, work) = prepare();
        assert!(work > 0);
        assert_eq!(prepare(), (first.clone(), 0));
        first
    };
    let _session = crate::kernel::VerificationSession::enter();
    let (second, work) = prepare();
    assert!(
        work > 0,
        "fresh sessions must prepare their own pointer payloads"
    );
    assert_eq!(prepare(), (second.clone(), 0));
    assert!(
        first
            .pointer_payload()
            .unwrap()
            .same_source_payload(second.pointer_payload().unwrap())
    );
}

#[test]
fn prepared_call_children_do_not_cross_threads_with_equal_session_generations() {
    let _session = crate::kernel::VerificationSession::enter();
    let application = SharedPureApplication::intern_fixture(
        "thread_pointer_argument".into(),
        vec![PureFunctionArgument::from(ProgramValue::Pointer(
            Pointer::new(
                Address::symbolic(Variable(1008517)),
                ProgramType::Int32Pointer,
            ),
        ))],
    );
    let first = application.common_argument(0).unwrap();
    let generation = crate::kernel::verification_session_generation();
    let other = std::thread::spawn(move || {
        for _ in 1..generation {
            let _session = crate::kernel::VerificationSession::enter();
        }
        let _session = crate::kernel::VerificationSession::enter();
        assert_eq!(crate::kernel::verification_session_generation(), generation);
        // The other thread prepares its own arguments (preparing charges);
        // the written pointer's payload is one handle, so the roots agree.
        let (other, work) = crate::instrumentation::measure_deterministic_work(|| {
            application.common_argument(0).unwrap()
        });
        assert!(work > 0, "another thread prepares its own pointer payload");
        other
    })
    .join()
    .unwrap();
    assert_eq!(first, other);
    assert!(
        first
            .pointer_payload()
            .unwrap()
            .same_source_payload(other.pointer_payload().unwrap())
    );
}

#[test]
fn opaque_call_children_borrow_their_producers_exact_argument_slot() {
    let _session = crate::kernel::VerificationSession::enter();
    let argument = PureFunctionArgument::from(crate::kernel::test_terms::bool_literal_value(
        crate::kernel::MachineIntegerType::UInt8,
        2,
    ));
    let name = "opaque_boolean_argument".to_string();
    let first = SharedPureApplication::intern_fixture(name.clone(), vec![argument.clone()]);
    let second = SharedPureApplication::intern_fixture(name, vec![argument.clone()]);
    assert_eq!(first, second);
    assert_ne!(first.payload_id(), second.payload_id());
    let mut import = KernelTermImport::default();
    assert!(first.common_argument(0).is_none());

    let machine = import.machine_call(MachineIntegerType::Int32, &first);
    let boolean = import.boolean_call(&first);
    let integer = import.integer(&IntegerTerm::PureFunctionApplication(first.clone()).into());
    let pointer = Pointer::new(
        Address::symbolic(Variable(1008520)),
        ProgramType::Int32Pointer,
    )
    .into_shared();
    let pointer = import.pointer_call(&first, vec![None], pointer);
    let KernelTermNode::PointerCall {
        call: pointer_call, ..
    } = pointer.node()
    else {
        panic!("pointer call");
    };
    for call in [&machine, &boolean, &integer, pointer_call] {
        let [child] = call.children() else {
            panic!("one exact argument");
        };
        assert!(matches!(child.node(), KernelTermNode::CallArgument(_)));
        assert!(std::ptr::eq(
            child.written_argument().unwrap(),
            &first.arguments()[0],
        ));
        assert_eq!(
            KernelTermExport::default().argument(child).unwrap(),
            argument
        );
    }

    let other = import.machine_call(MachineIntegerType::Int32, &second);
    assert_ne!(machine.children(), other.children());
    let other = import.integer(&IntegerTerm::PureFunctionApplication(second.clone()).into());
    assert_ne!(integer.children(), other.children());
    let [child] = other.children() else {
        panic!("one exact argument");
    };
    assert!(matches!(child.node(), KernelTermNode::CallArgument(_)));
    assert!(std::ptr::eq(
        child.written_argument().unwrap(),
        &second.arguments()[0],
    ));
    assert_eq!(
        KernelTermExport::default().integer(&integer).unwrap(),
        KernelTermExport::default().integer(&other).unwrap()
    );
}

/// A null array views no memory, so a null array argument formed at
/// different states is one term, while a non-null one keeps its states apart.
#[test]
fn a_null_array_argument_is_formed_at_no_state() {
    let _session = crate::kernel::VerificationSession::enter();
    let empty = crate::kernel::ProgramPoint::of_memory(&SymbolicMemory::new());
    let other =
        crate::kernel::ProgramPoint::of_memory(&SymbolicMemory::new().with_block("local:x", 8));
    let pointer = |address: Address| {
        KernelTerm::shared_pointer_value(
            Pointer::new(address, ProgramType::Int32Pointer).into_shared(),
        )
    };
    let array = |point: &crate::kernel::ProgramPoint, pointer: &KernelTerm| {
        KernelTerm::shared_array_reference(Some(point.clone()), pointer.clone(), ProgramType::Int32)
            .unwrap()
    };
    let null = pointer(Address::null());
    assert_eq!(array(&empty, &null), array(&other, &null));
    // A null address can be used at two cell types. It never erases
    // the distinction between the references or between their keys.
    let ints = array(&empty, &null);
    let bytes =
        KernelTerm::shared_array_reference(Some(other.clone()), null.clone(), ProgramType::UInt8)
            .unwrap();
    assert_ne!(ints, bytes);
    assert_ne!(
        KernelTerm::observe_pointer_argument(&ints),
        KernelTerm::observe_pointer_argument(&bytes)
    );
    assert_eq!(bytes.ty(), &KernelType::ArrayRef(ProgramType::UInt8));
    let exported = KernelTermExport::default().argument(&bytes).unwrap();
    assert_eq!(exported.value_type(), *bytes.ty());
    assert!(matches!(
        exported,
        PureFunctionArgument::ArrayRef { point: None, .. }
    ));
    let symbolic = pointer(Address::symbolic(Variable(1008601)));
    assert!(
        KernelTerm::shared_array_reference(None, symbolic.clone(), ProgramType::UInt8).is_none()
    );
    assert!(
        KernelTerm::shared_array_reference(None, symbolic.clone(), ProgramType::Void).is_none()
    );
    assert!(
        KernelTerm::shared_array_reference(None, KernelTerm::int32_literal(2), ProgramType::Int32)
            .is_none()
    );
    assert_ne!(array(&empty, &symbolic), array(&other, &symbolic));
}

#[test]
fn opaque_call_observation_borrows_the_written_argument_slot() {
    let _session = crate::kernel::VerificationSession::enter();
    let native = PureFunctionArgument::from(crate::kernel::test_terms::bool_literal_value(
        crate::kernel::MachineIntegerType::UInt8,
        2,
    ));
    let build = || {
        let producer =
            SharedPureApplication::intern_fixture("opaque_bool_input".into(), vec![native.clone()]);
        let call = KernelTermImport::default().machine_call(MachineIntegerType::Int32, &producer);
        let child = call.children()[0].clone();
        assert!(std::ptr::eq(
            child.written_argument().unwrap(),
            &producer.arguments()[0],
        ));
        child
    };
    let first = build();
    let second = build();
    assert_ne!(first, second);
    let observe = |term: &KernelTerm| {
        assert_eq!(term.ty(), &KernelType::Program(ProgramType::Bool));
        KernelTerm::observe_written_argument(term)
    };
    let key = observe(&first);
    assert!(std::ptr::eq(
        key.written_argument().unwrap(),
        first.written_argument().unwrap(),
    ));
    assert_eq!(key, observe(&second));
    let direct = KernelTermImport::default().argument(&native);
    assert_ne!(direct, first);
    assert_eq!(observe(&direct), key);
    assert_eq!(KernelTermExport::default().argument(&key).unwrap(), native);
    let crate::kernel::program_argument!(ProgramValue::Bool(word)) = &native else {
        panic!("Boolean input")
    };
    for root in [first, second, direct, key] {
        assert_eq!(
            root.scalar_storage_key(),
            word.operand_root().scalar_storage_key()
        );
        assert!(!root.has_cached_native_argument());
    }
}

#[test]
fn written_comparison_reads_keep_the_point_of_a_scalar_call_argument() {
    use crate::kernel::{AddressBase, LoadKind, ProgramPoint, SymbolicMemory, VerificationSession};
    let _session = VerificationSession::enter();
    let address = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(4));
    let point = ProgramPoint::at(&crate::kernel::intern_memory(SymbolicMemory::new()));
    let read = roots::read_root(
        MachineIntegerType::UInt32,
        point.clone(),
        address.clone(),
        LoadKind::UInt32,
    );
    let application = SharedPureApplication::slot_fixture(
        "read_input".into(),
        &[crate::kernel::ApplicationSlot::scalar_fixture(
            ProgramValue::UInt32(roots::retained_uint32(read)),
        )],
    );
    let argument = KernelTerm::written_call_argument(&application, 0);
    let root = KernelTerm::boolean_comparison_raw(
        MachineIntegerType::UInt32,
        CompareRelation::Equal,
        [argument, KernelTerm::int32_literal(0)],
    );
    let (_, _, [left, _]) = BooleanOperandView::Shared(&root).comparison().unwrap();
    assert_eq!(
        left.written_read_point(),
        Some((&point, address.clone(), LoadKind::UInt32))
    );
}

#[test]
fn a_word_call_argument_borrows_its_selected_read_before_any_written_output() {
    let _session = crate::kernel::VerificationSession::enter();
    let point = crate::kernel::ExecutionState::new()
        .begin_function_entry_memory()
        .program_point()
        .for_exact_read();
    let cell = Address::symbolic(Variable(1_008_561));
    let variable = Variable(1_008_562);
    let bare = || WrittenWordSlot::rewritten_argument(roots::uint32_var(variable)).unwrap();
    let work = [2, 256].map(|arity| {
        let read = roots::read_root(
            MachineIntegerType::UInt16,
            point.clone(),
            cell.clone(),
            LoadKind::UInt16,
        );
        let inner = KernelTerm::written_word_call(
            MachineIntegerType::UInt32,
            "written_word".into(),
            [
                bare(),
                WrittenWordSlot::rewritten_argument(read.clone()).unwrap(),
                WrittenWordSlot::untyped_call("unselected".into(), (0..arity).map(|_| bare())),
            ],
        );
        let application = SharedPureApplication::slot_fixture(
            "selected_argument".into(),
            &[
                crate::kernel::ApplicationSlot::scalar_fixture(ProgramValue::UInt32(
                    crate::kernel::RetainedUInt32::from_built_root(&inner).unwrap(),
                )),
                crate::kernel::ApplicationSlot::scalar_fixture(ProgramValue::UInt16(
                    crate::kernel::RetainedUInt16::from_exact_root(&read).unwrap(),
                )),
            ],
        );
        let descriptor = KernelTerm::written_call_argument(&application, 0);
        let exports = KernelTermExport::machine_export_count();
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            let (name, slots) = MachineOperandView::Shared(&descriptor).word_call().unwrap();
            assert_eq!(name, "written_word");
            let (format, arg) = slots.argument(0).unwrap();
            assert_eq!(format, None);
            assert_eq!(arg.variable(), Some(&variable));
            let (format, arg) = slots.argument(1).unwrap();
            assert_eq!(format, None);
            let (selected, address, kind) = arg.written_read_point().unwrap();
            assert!(selected.written_read_key() == point.written_read_key());
            assert_eq!((address, kind), (cell.clone(), LoadKind::UInt16));
        });
        assert_eq!(descriptor.ty(), &KernelType::Program(ProgramType::UInt32));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!application.has_native_call_output());
        assert!(!application.has_written_scalar_argument_output(0));
        assert!(!application.has_written_scalar_argument_output(1));
        let producer = descriptor.written_machine_slot().unwrap().root().unwrap();
        let (_, [_, _, WrittenWordSlot::Call(sibling)]) =
            producer.node().written_word_slots().unwrap()
        else {
            panic!("retained unsized sibling");
        };
        assert!(!producer.node().written_call_has_native_output());
        assert!(!sibling.has_native_output());
        assert_eq!(
            KernelTermExport::default().argument(&descriptor).unwrap(),
            PureFunctionArgument::from(ProgramValue::UInt32(
                crate::kernel::RetainedUInt32::from_built_root(&inner).unwrap()
            )),
        );
        work
    });
    assert_eq!(work[0], work[1]);
}

#[test]
fn selected_machine_call_values_keep_the_producer_during_typed_read_recording() {
    use crate::kernel::ExecutionValue;
    use crate::kernel::eval::typed_reads::{ReadScope, ReadType, get_at, record_execution_at};

    let _session = crate::kernel::VerificationSession::enter();
    let _observations = ReadScope::enter();
    let point = crate::kernel::ExecutionState::new()
        .begin_function_entry_memory()
        .program_point();
    let entry = point.clone().for_exact_read();
    let cell = Address::symbolic(Variable(1_008_571));
    let result_cell = Address::symbolic(Variable(1_008_572));
    let format = MachineIntegerType::UInt16;
    let read = roots::read_root(format, entry.clone(), cell.clone(), LoadKind::UInt16);
    let call = KernelTerm::written_word_call(
        format,
        "selected_word".into(),
        [WrittenWordSlot::rewritten_argument(read).unwrap()],
    );
    let expected_observation = SharedMachineIntegerTerm::from_shared(
        format,
        KernelTerm::machine_observation_leaf(
            format,
            SharedMachineIntegerTerm::from_selected_word_call(format, &call).unwrap(),
        ),
    )
    .unwrap();
    let application = SharedPureApplication::slot_fixture(
        "mixed".into(),
        &[
            crate::kernel::ApplicationSlot::scalar_fixture(ProgramValue::UInt16(
                crate::kernel::RetainedUInt16::from_built_root(&call).unwrap(),
            )),
            crate::kernel::ApplicationSlot::new(PureFunctionArgument::Integer(
                IntegerTerm::constant_i64(17).into(),
            )),
        ],
    );
    let descriptor = KernelTerm::written_call_argument(&application, 0);
    let value = ExecutionValue::from(descriptor.clone());
    let exports = KernelTermExport::machine_export_count();
    record_execution_at(&point, &result_cell, &value);
    let selected = get_at(&point, &result_cell, ReadType::Integer(format)).unwrap();
    assert_eq!(selected.root(), Some(&descriptor));
    let (actual_format, MachineOperandView::Shared(root)) =
        selected.value().written_machine().unwrap();
    assert_eq!(actual_format, format);
    assert_eq!(
        Some(root),
        application.written_machine_argument(0).unwrap().root()
    );
    let (name, arguments) = MachineOperandView::Shared(root).word_call().unwrap();
    assert_eq!(name, "selected_word");
    let (_, argument) = arguments.argument(0).unwrap();
    let (selected_point, selected_cell, kind) = argument.written_read_point().unwrap();
    assert!(selected_point.written_read_key() == entry.written_read_key());
    assert_eq!((selected_cell, kind), (cell, LoadKind::UInt16));
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    assert!(!application.has_written_scalar_argument_output(0));
    assert!(!application.has_native_call_output());
    assert_eq!(
        SharedMachineIntegerTerm::observe_shared(format, root.clone()),
        Some(expected_observation),
    );
    assert!(!root.node().written_call_has_native_output());
}

#[test]
fn exact_call_float_slots_use_their_selected_producers() {
    use crate::kernel::execution_value::storage_keys::ProgramStorageKey;

    let _session = crate::kernel::VerificationSession::enter();
    let variable = Variable(1_008_581);
    let format = KernelFloatType::Float64;
    let concrete = format.retain(format.literal_from_bits(0x8000_0000_0000_0000));
    let symbolic = format.retain(KernelTerm::variable(
        KernelType::Program(ProgramType::Float64),
        variable,
    ));
    let integer = crate::kernel::int16(7);
    let values = [concrete, symbolic, integer];
    let arguments = values.clone().map(PureFunctionArgument::from);
    let application = SharedPureApplication::slot_fixture(
        "selected_scalar".into(),
        &values.map(crate::kernel::ApplicationSlot::scalar_fixture),
    );
    let exports = KernelTermExport::float_export_count();
    let call = KernelTermImport::for_exact_field_inputs().boolean_call(&application);
    let children = call.children();
    assert!(
        children
            .iter()
            .all(|root| matches!(root.node(), KernelTermNode::CallArgument(_)))
    );
    assert_eq!(
        FloatOperandView::from_shared(&children[0])
            .unwrap()
            .literal_bits(),
        Some(0x8000_0000_0000_0000)
    );
    assert_eq!(
        FloatOperandView::from_shared(&children[1])
            .unwrap()
            .variable(),
        Some(variable)
    );
    for (index, root) in children.iter().enumerate() {
        let producer = application.written_scalar_argument(index).unwrap();
        let ProgramStorageKey::Scalar(_, key) = producer.storage_key() else {
            panic!("scalar storage key");
        };
        assert_eq!(root.scalar_storage_key(), *key);
        assert!(!application.has_written_scalar_argument_output(index));
    }
    assert!(!application.has_native_call_output());
    assert_eq!(KernelTermExport::float_export_count(), exports);
    for (root, expected) in children.iter().zip(&arguments) {
        assert_eq!(
            &KernelTermExport::default().argument(root).unwrap(),
            expected
        );
    }
}

#[test]
fn exact_call_import_types_pointer_integer_slots_without_materializing_them() {
    use crate::kernel::PointerIntegerValue;

    let _session = crate::kernel::VerificationSession::enter();
    let word = PureFunctionArgument::from(ProgramValue::PointerInteger(PointerIntegerValue {
        numeric: Box::new(ProgramValue::uint64_literal(17)),
        pointer: Box::new(Pointer::new(
            Address::symbolic(Variable(1_008_580)),
            ProgramType::Int32Pointer,
        )),
        kind: PointerIntegerKind::unchanged_word(),
    }));
    let descriptor = PureFunctionArgument::Integer(IntegerTerm::constant_i64(19).into());
    let application = SharedPureApplication::intern_fixture(
        "exact_word_slot".into(),
        vec![
            word.clone(),
            PureFunctionArgument::from(ProgramValue::uint64_literal(23)),
            descriptor.clone(),
        ],
    );

    let call = KernelTermImport::for_exact_field_inputs().boolean_call(&application);
    let selected = call.written_boolean_application().unwrap();
    assert_eq!(selected.name(), "exact_word_slot");
    let Some(ApplicationArgumentView::Scalar(producer)) = selected.argument_slot(0) else {
        panic!("retained selected word");
    };
    assert!(producer.is_pointer_integer());
    assert_eq!(producer.program_type(), ProgramType::UInt64);
    assert!(matches!(
        call.children()[0].node(),
        KernelTermNode::CallArgument(_)
    ));
    assert_eq!(
        call.children()[0].ty(),
        &KernelType::Program(ProgramType::UInt64)
    );
    assert!(
        matches!(selected.argument_slot(2), Some(ApplicationArgumentView::Descriptor(argument)) if argument == &descriptor)
    );
    assert!(selected.argument_slot(3).is_none());
    assert!(!selected.has_native_call_output());
    assert!(!selected.has_written_scalar_argument_output(0));
    assert!(!selected.has_written_scalar_argument_output(1));
    assert_eq!(selected.argument(0), &word);
    assert!(!selected.has_written_scalar_argument_output(1));
    assert!(!selected.has_native_call_output());
}

#[test]
fn literal_integer_comparison_reads_a_written_integer_argument() {
    let literal = SharedIntegerTerm::from_root(KernelTerm::integer_literal(7.into()));
    let source = SharedPureApplication::intern_fixture(
        "integer_input".into(),
        vec![PureFunctionArgument::Integer(literal.clone())],
    );
    let wrapped = KernelTerm::written_call_argument(&source, 0);
    let root = KernelTerm::integer_comparison(
        IntegerComparisonOperator::Equal,
        [wrapped, literal.root().clone()],
    )
    .unwrap();
    assert_eq!(
        crate::kernel::proof::integer_arithmetic::literal_integer_comparison_value(
            BooleanOperandView::Shared(&root)
        ),
        Some(true)
    );
    let facts = crate::kernel::ConditionFacts::default().with_inserted(
        crate::kernel::IntegerComparisonOperator::Equal.written(literal.clone(), literal),
        false,
    );
    let query = StoredConditionTerm::from_root(root.clone()).unwrap();
    assert_eq!(facts.stored_value(&query), Some(false));
    assert!(!root.has_cached_native_argument());
}
