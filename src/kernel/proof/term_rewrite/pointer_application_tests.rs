use super::*;
use crate::kernel::test_terms::{
    click_call, int32_fold_node, int32_literal, int32_read, int32_variable, machine_binary,
    machine_read, scale_int32, uint64_literal, uint64_var,
};
use crate::kernel::{CompareRelation, MachineIntegerType};

fn call(name: &str, arguments: Vec<PureFunctionArgument>) -> Address {
    Address::new(
        AddressBase::PureFunctionApplication(SharedPureApplication::intern(name.into(), arguments)),
        AddressOffset::constant(0),
    )
}
fn argument(pointer: Address) -> PureFunctionArgument {
    PureFunctionArgument::Value(ProgramValue::typed_pointer(
        pointer,
        ProgramType::Int32Pointer,
    ))
}

#[test]
fn rewriting_an_opaque_pointer_application_to_zero_gives_a_typed_null() {
    let _session = VerificationSession::enter();
    let address = call(
        "parent",
        vec![argument(Address::symbolic(Variable(1008327)))],
    );
    let null = Address::null();
    let pointer = Pointer::new(address.clone(), ProgramType::Int32Pointer);
    let value = ProgramValue::Pointer(pointer.clone());
    assert_eq!(
        TermRewrite::for_pointer_exact(&address, &null).value(&value),
        ProgramValue::typed_pointer(null.clone(), ProgramType::Int32Pointer),
    );

    let origin = Address::symbolic(Variable(1008328));
    let value = ProgramValue::Pointer(pointer.with_provenance(origin.clone()));
    let ProgramValue::Pointer(rewritten) =
        TermRewrite::for_pointer_exact(&address, &null).value(&value)
    else {
        panic!("expected a pointer");
    };
    assert_eq!(rewritten.address(), &null);
    assert_eq!(rewritten.provenance(), &origin);
}

#[test]
fn rewriting_an_exact_scalar_read_keeps_its_named_point() {
    let _session = VerificationSession::enter();
    let memory = SymbolicMemory::new();
    let point = ProgramPoint::starting_at(&memory).for_exact_read();
    let other = ProgramPoint::starting_at(&memory).for_exact_read();
    assert_ne!(point.id(), other.id());
    let source = Address::symbolic(Variable(1008322));
    let target = Address::symbolic(Variable(1008323));
    let read = |point: &ProgramPoint, address: &Address| {
        machine_read(
            MachineIntegerType::UInt64,
            point.clone(),
            address.clone(),
            LoadKind::Bits64,
        )
    };
    let original = read(&point, &source);
    let expected = read(&point, &target);
    let source_pointer = Pointer::new(source.clone(), ProgramType::UInt64Pointer);
    let target_pointer = Pointer::new(target.clone(), ProgramType::UInt64Pointer);
    for mut rewrite in [
        TermRewrite::for_pointer_exact(&source, &target),
        TermRewrite::for_pointer_value_exact(&source_pointer, &target_pointer),
    ] {
        let exports = KernelTermExport::machine_export_count();
        let rewritten = rewrite.shared_machine_operand(&original).unwrap();
        assert_eq!(rewrite.refusal(), None);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(rewritten, expected);
        assert_ne!(rewritten, read(&other, &target));
    }
}

#[test]
fn rewriting_an_exact_scalar_index_keeps_its_named_point() {
    let _session = VerificationSession::enter();
    let point = ProgramPoint::starting_at(&SymbolicMemory::new()).for_exact_read();
    let pointer = Address::symbolic(Variable(1008324));
    let read = |address: Address| {
        machine_read(
            MachineIntegerType::UInt32,
            point.clone(),
            address,
            LoadKind::UInt32,
        )
    };
    let from = AddressOffset::constant(0);
    let to = AddressOffset::constant(4);
    let expected = read(pointer.offset_by_bytes(4));
    let exports = KernelTermExport::machine_export_count();
    let mut offset = TermRewrite::for_pointer_offset_exact(&from, &to);
    assert_eq!(
        offset
            .shared_machine_operand(&read(pointer.clone()))
            .unwrap(),
        expected
    );
    assert_eq!(offset.refusal(), None);

    let variable = int32_variable(1008325);
    let replacement = int32_literal(4);
    let indexed = pointer.with_offset(scale_int32(variable.clone(), 1));
    let mut addresses = TermRewrite::for_bits_checked(&variable, &replacement);
    let new_address = addresses.pointer(&indexed);
    assert_eq!(addresses.refusal(), None);
    assert_ne!(new_address, indexed);
    let mut words = TermRewrite::for_bits_checked(&variable, &replacement);
    assert_eq!(
        words.shared_machine_operand(&read(indexed)).unwrap(),
        read(new_address)
    );
    assert_eq!(words.refusal(), None);
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

#[test]
fn rewriting_a_scalar_store_read_keeps_its_program_point() {
    let _session = VerificationSession::enter();
    let source = SymbolicMemory::local_pointer("stored_word");
    let target = Address::symbolic(Variable(1008326));
    let kind = LoadKind::Int32;
    let state = ExecutionState::new().with_memory(
        SymbolicMemory::new()
            .with_declared_scalar_block(source.base.clone(), 4, ProgramType::Int32)
            .store(source.clone(), int32(8)),
    );
    let version = state
        .program_point()
        .indexed_integer_version(&source, kind)
        .unwrap();
    assert!(version.indexed_stored_value().is_some());
    let original = int32_read(version.clone(), source.clone());

    let source_pointer = Pointer::new(source.clone(), ProgramType::Int32Pointer);
    let target_pointer = Pointer::new(target.clone(), ProgramType::Int32Pointer);
    for mut rewrite in [
        TermRewrite::for_pointer_exact(&source, &target),
        TermRewrite::for_pointer_value_exact(&source_pointer, &target_pointer),
    ] {
        let exports = KernelTermExport::machine_export_count();
        let rewritten = rewrite.shared_machine_operand(&original).unwrap();
        assert_eq!(rewrite.refusal(), None);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        let (point, address, load_kind) = rewritten
            .borrowed_read_descriptor()
            .expect("the rewritten term is a read");
        assert_eq!(point.read_version_id(), version.read_version_id());
        assert!(point.is_exact_read());
        assert!(point.indexed_stored_value().is_none());
        assert_eq!(*address, target);
        assert_eq!(load_kind, kind);
    }
}

#[test]
fn rewriting_a_scalar_caller_store_read_keeps_its_program_point() {
    let _session = VerificationSession::enter();
    let source = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(4));
    let target = source.offset_by_bytes(8);
    let kind = LoadKind::Int32;
    let entry = ExecutionState::new().begin_function_entry_memory();
    let state = entry
        .clone()
        .with_memory(entry.memory().clone().store(source.clone(), int32(8)));
    let version = state
        .program_point()
        .indexed_integer_version(&source, kind)
        .expect("indexed caller store");
    assert!(version.indexed_stored_value().is_some());
    let original = int32_read(version.clone(), source.clone());
    let exports = KernelTermExport::machine_export_count();
    let mut rewrite = TermRewrite::for_pointer_exact(&source, &target);
    let rewritten = rewrite.shared_machine_operand(&original).unwrap();
    assert_eq!(rewrite.refusal(), None);
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    let (point, address, load_kind) = rewritten
        .borrowed_read_descriptor()
        .expect("the rewritten term is a read");
    assert_eq!(point.read_version_id(), version.read_version_id());
    assert!(point.is_exact_read());
    assert!(point.indexed_stored_value().is_none());
    assert_eq!(*address, target);
    assert_eq!(load_kind, kind);
}

#[test]
fn pure_pointer_calls_preserve_identity_and_do_not_imply_separation() {
    let p = Address::symbolic(Variable(410));
    let q = Address::symbolic(Variable(411));
    let a = call("select", vec![argument(p.clone())]);
    let b = call("select", vec![argument(q)]);
    assert_eq!(a, call("select", vec![argument(p)]));
    assert_ne!(a, b);
    assert!(!a.blocks_proven_distinct(&b));
    let heap = Address::new(AddressBase::Heap(55), AddressOffset::constant(0));
    assert!(!a.blocks_proven_distinct(&heap));
    assert!(!heap.blocks_proven_distinct(&a));
    assert_ne!(a, call("different", vec![]));
}

#[test]
fn pure_pointer_rewrite_preserves_offsets_and_distinct_arguments() {
    let p = Address::symbolic(Variable(410));
    let q = Address::symbolic(Variable(411));
    let mut input = call("select", vec![argument(p.clone()), argument(q.clone())]);
    input.set_offset(AddressOffset::constant(8));
    let replacement = Address::new("target".into(), AddressOffset::constant(4));
    let mut expected = call("select", vec![argument(replacement.clone()), argument(q)]);
    expected.set_offset(input.offset.clone());
    let mut rewrite = TermRewrite::for_pointer_variable(Variable(410), &replacement);
    assert_eq!(rewrite.pointer(&input), expected);
    assert_eq!(rewrite.refusal(), None);
}

#[test]
fn pure_pointer_arguments_respect_match_binders_and_avoid_capture() {
    let bound = Variable(500);
    let free = Variable(501);
    let variants: std::sync::Arc<[AlgebraicVariantType]> = vec![AlgebraicVariantType {
        name: "Node".into(),
        fields: vec![AlgebraicValueType::Program(ProgramType::Int32Pointer)],
    }]
    .into();
    let algebraic_type = AlgebraicType {
        rigid: false,
        name: "PointerScope".into(),
        arguments: vec![],
        variants: variants.clone(),
        schemas: std::sync::Arc::new(AlgebraicSchemas::new(BTreeMap::from([(
            AlgebraicValueType::Algebraic {
                name: "PointerScope".into(),
                arguments: vec![],
            },
            variants,
        )]))),
    };
    let scrutinee = KernelTermImport::default().algebraic(&AlgebraicTerm {
        algebraic_type,
        node: AlgebraicTermNode::Variable(Variable(502)),
    });
    let selection = |first: Address, second: Address| {
        argument(call("select", vec![argument(first), argument(second)]))
    };
    let input = KernelMatch::new(
        KernelType::Program(ProgramType::Int32),
        scrutinee,
        vec![KernelMatchArm::import(
            &mut KernelTermImport::default(),
            "Node",
            &[AlgebraicValue::Program(ProgramValue::typed_pointer(
                Address::symbolic(bound),
                ProgramType::Int32Pointer,
            ))],
            click_call(
                "observe",
                vec![selection(Address::symbolic(bound), Address::symbolic(free))],
                DeclaredResultType::int32(),
            ),
            &Default::default(),
        )],
    )
    .unwrap()
    .into_term();
    let replacement = call("replacement", vec![argument(Address::symbolic(bound))]);
    let exports = KernelTermExport::machine_export_count();
    let mut rewrite = TermRewrite::for_pointer_variable(free, &replacement);
    let result = rewrite.shared_machine_operand(&input).unwrap();
    assert_eq!(rewrite.refusal(), None);
    let KernelTermNode::Match(matched) = result.node() else {
        panic!("lost match")
    };
    let AlgebraicValue::Program(ProgramValue::Pointer(renamed)) = KernelMatchArm::export_binding(
        &matched.arms[0].bindings[0],
        &mut KernelTermExport::default(),
    )
    .unwrap() else {
        panic!("lost binder")
    };
    assert_ne!(renamed.address(), &Address::symbolic(bound));
    // A call argument is keyed by the exact producer allocation. Check the
    // rewritten call's own descriptor, including both nested pointer arguments.
    let body = &matched.arguments[1];
    assert_eq!(body.ty(), &KernelType::Program(ProgramType::Int32));
    let application = body.captured_machine_application().expect("retained call");
    assert_eq!(application.name(), "observe");
    assert_eq!(application.declared().get(), Some(body.ty()));
    assert_eq!(
        application.arguments(),
        &[selection(renamed.address().clone(), replacement.clone())]
    );
    let unrelated = Address::symbolic(Variable(503));
    let mut shadowed = TermRewrite::for_pointer_variable(bound, &unrelated);
    assert_eq!(shadowed.shared_machine_operand(&input).unwrap(), input);
    assert_eq!(shadowed.refusal(), None);

    let source = Address::symbolic(free);
    let mut exact = TermRewrite::for_pointer_exact(&source, &replacement);
    let _ = exact.shared_machine_operand(&input);
    assert_eq!(exact.refusal(), Some(RewriteRefusal::UnsupportedScope));
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

#[test]
fn pure_pointer_capture_cache_does_not_hide_a_free_occurrence_after_a_fold() {
    let item = Variable(610);
    let application = call(
        "select",
        vec![PureFunctionArgument::Value(crate::kernel::int32(
            crate::kernel::StoredMachineTerm::variable(
                crate::kernel::MachineIntegerType::Int32,
                item,
            ),
        ))],
    );
    let observed = click_call(
        "observe",
        vec![argument(application)],
        DeclaredResultType::int32(),
    );
    let fold = int32_fold_node(
        int32_literal(0),
        int32_literal(4),
        int32_literal(0),
        Variable(611),
        item,
        observed.clone(),
    );
    let proposition = Proposition::condition_is(
        crate::kernel::StoredConditionTerm::from_written_machine_comparison(
            MachineIntegerType::Int32,
            CompareRelation::Equal,
            [
                MachineOperandView::Shared(&fold),
                MachineOperandView::Shared(&observed),
            ],
        ),
        true,
    );
    let mut variables = BTreeSet::new();
    crate::kernel::prelude::collect_proposition_capture_variables(&proposition, &mut variables);
    assert!(
        variables.contains(&item),
        "the right occurrence is outside the fold's binder"
    );
}

#[cfg(test)]
mod scaling_tests {
    include!("../../../scaling_tests/kernel/proof/term_rewrite/pointer_application_tests.rs");
}

#[test]
fn numeric_pointer_rewrites_preserve_origin_and_selected_bounds() {
    let source = Address::symbolic(Variable(420));
    let target = Address::new("target".into(), AddressOffset::constant(0));
    let original = Pointer::new(source.clone(), ProgramType::Int32Pointer).with_bounds(Some(
        SubobjectBounds::new(
            source.clone(),
            MachineOperandView::Shared(&int32_literal(4)),
        ),
    ));
    for mut rewrite in [
        TermRewrite::for_pointer_address_variable(Variable(420), &target),
        TermRewrite::for_pointer_exact(&source, &target),
    ] {
        let ProgramValue::Pointer(result) = rewrite.value(&ProgramValue::Pointer(original.clone()))
        else {
            panic!("pointer rewrite changed the value's type")
        };
        assert_eq!(result.address(), &target);
        assert_eq!(result.provenance(), original.provenance());
        assert_eq!(result.bounds_owner(), original.bounds_owner());
        assert_eq!(
            *result.bounds().unwrap().width(),
            crate::kernel::test_terms::machine_literal(crate::kernel::MachineIntegerType::Int32, 4)
        );
        assert_eq!(result.bounds().unwrap().start(), &target);
        assert_ne!(
            result,
            Pointer::new(target.clone(), ProgramType::Int32Pointer)
        );
    }
}

#[test]
fn full_pointer_rewrite_changes_read_storage_without_inventing_its_origin() {
    let _session = crate::kernel::VerificationSession::enter();
    let memory = intern_memory(SymbolicMemory::new());
    let p = Pointer::new(Address::symbolic(Variable(421)), ProgramType::Int32Pointer);
    let q = Pointer::new(Address::symbolic(Variable(422)), ProgramType::Int32Pointer);
    let other = Address::symbolic(Variable(423));
    let read = Pointer::from_read(
        other.clone(),
        ProgramType::Int32Pointer,
        &memory,
        p.address(),
    );
    let mut rewrite = TermRewrite::for_pointer_value_exact(&p, &q);
    let ProgramValue::Pointer(changed) = rewrite.value(&ProgramValue::Pointer(read.clone())) else {
        panic!("read changed type")
    };
    let expected_origin = Address::loaded_value(&memory, q.address());
    assert_eq!(changed.address(), &other);
    assert_eq!(changed.provenance(), &expected_origin);
    assert_eq!(changed.bounds_owner(), Some(&expected_origin));
    // The same address-only rewrite cannot substitute a read's full value.
    let mut numeric = TermRewrite::for_pointer_exact(p.address(), q.address());
    assert_eq!(
        numeric.value(&ProgramValue::Pointer(read.clone())),
        ProgramValue::Pointer(read)
    );
    // Matching the pointee address does not match the read's storage cell.
    let read = Pointer::from_read(
        p.address().clone(),
        ProgramType::Int32Pointer,
        &memory,
        &other,
    );
    let mut rewrite = TermRewrite::for_pointer_value_exact(&p, &q);
    assert_eq!(
        rewrite.value(&ProgramValue::Pointer(read.clone())),
        ProgramValue::Pointer(read.with_address(q.address().clone())),
    );
}

#[test]
fn memory_relationship_rewrite_transports_only_a_complete_pointer_carrier() {
    let _session = crate::kernel::VerificationSession::enter();
    let retained_state = intern_memory(SymbolicMemory::new());
    let storage = Address::symbolic(Variable(424_100));
    let source = Pointer::from_read(
        Address::symbolic(Variable(424_101)),
        ProgramType::Int32Pointer,
        &retained_state,
        &storage,
    );
    let target_base = Address::new(AddressBase::Heap(424_102), AddressOffset::constant(0));
    let target = Pointer::new(target_base.clone(), ProgramType::Int32Pointer).with_bounds(Some(
        SubobjectBounds::new(target_base, MachineOperandView::Shared(&int32_literal(4))),
    ));
    let relationship = |value: &Pointer| Proposition::ResourceContains {
        parent: Box::new(Resource::Composite {
            name: "holder".into(),
            arguments: vec![AlgebraicValue::Program(ProgramValue::Pointer(
                value.clone(),
            ))]
            .into(),
        }),
        child: Box::new(Resource::Memory(MemoryRange::from_pointer_value(
            value,
            MachineOperandView::Shared(&int32_literal(0)),
            MachineOperandView::Shared(&int32_literal(1)),
            4,
        ))),
    };
    let input = relationship(&source);
    let mut full = TermRewrite::for_pointer_value_exact(&source, &target);
    assert_eq!(full.proposition(&input), relationship(&target));
    assert!(full.refusal().is_none());
    let mut numeric = TermRewrite::for_pointer_exact(source.address(), target.address());
    let rewritten = numeric.proposition(&input);
    let Proposition::ResourceContains { child, .. } = rewritten else {
        panic!("containment")
    };
    let Resource::Memory(range) = child.as_ref() else {
        panic!("memory")
    };
    assert_eq!(range.base(), target.address());
    assert_eq!(&range.provenance, source.provenance());
    assert_eq!(range.carrier_owner(), source.bounds_owner());
    assert!(!range.carrier_known());
}

#[test]
fn a_full_pointer_rewrite_does_not_adopt_another_read_carrier_at_the_same_address() {
    let _session = crate::kernel::VerificationSession::enter();
    let retained_state = intern_memory(SymbolicMemory::new());
    let raw = Address::symbolic(Variable(424_110));
    let source = Pointer::from_read(
        raw.clone(),
        ProgramType::Int32Pointer,
        &retained_state,
        &Address::symbolic(Variable(424_111)),
    );
    let unrelated = Pointer::from_read(
        raw,
        ProgramType::Int32Pointer,
        &retained_state,
        &Address::symbolic(Variable(424_112)),
    );
    let target = Pointer::new(
        Address::new(AddressBase::Heap(424_113), AddressOffset::constant(0)),
        ProgramType::Int32Pointer,
    );
    let input = Proposition::ResourceSeparate {
        left: Box::new(Resource::Memory(MemoryRange::from_pointer_value(
            &unrelated,
            MachineOperandView::Shared(&int32_literal(0)),
            MachineOperandView::Shared(&int32_literal(1)),
            4,
        ))),
        right: Box::new(Resource::Memory(
            crate::kernel::test_terms::int32_literal_range(
                Address::symbolic(Variable(424_114)),
                0,
                1,
            ),
        )),
    };
    let mut rewrite = TermRewrite::for_pointer_value_exact(&source, &target);
    let Proposition::ResourceSeparate { left, .. } = rewrite.proposition(&input) else {
        panic!("separation")
    };
    let Resource::Memory(range) = left.as_ref() else {
        panic!("memory")
    };
    assert_eq!(range.base(), target.address());
    assert_eq!(&range.provenance, unrelated.provenance());
    assert_eq!(range.carrier_owner(), unrelated.bounds_owner());
    assert!(!range.carrier_known());
}

#[test]
fn full_program_argument_pointer_rewrite_reaches_a_displaced_copy() {
    let parameter = |id| {
        Pointer::new(
            Address::new(
                AddressBase::ExternalArgument,
                scale_int32(int32_variable(id), 1),
            ),
            ProgramType::UInt8Pointer,
        )
    };
    let base = parameter(916_201);
    let middle = parameter(916_202);
    let replacement = base.clone().with_address(base.address().offset_by_bytes(2));
    let displaced = middle
        .clone()
        .with_address(middle.address().offset_by_bytes(3));
    let mut rewrite = TermRewrite::for_pointer_value_exact(&middle, &replacement);
    let ProgramValue::Pointer(actual) = rewrite.value(&ProgramValue::Pointer(displaced)) else {
        panic!("pointer rewrite changed type")
    };
    let expected = base.address().offset_by_bytes(5);
    assert_eq!(actual.address().base, expected.base);
    assert_eq!(
        crate::kernel::eval::canonical_offset_term(&actual.address().offset),
        crate::kernel::eval::canonical_offset_term(&expected.offset)
    );
    assert_eq!(actual.provenance(), base.provenance());
    assert_eq!(actual.bounds_owner(), base.bounds_owner());

    let mut numeric = TermRewrite::for_pointer_exact(middle.address(), replacement.address());
    let ProgramValue::Pointer(address_only) = numeric.value(&ProgramValue::Pointer(middle.clone()))
    else {
        panic!("address rewrite changed type")
    };
    assert_eq!(address_only.provenance(), middle.provenance());
    assert_eq!(address_only.bounds_owner(), middle.bounds_owner());
}

#[test]
fn displaced_symbolic_pointer_rewrite_keeps_selected_bounds() {
    let source = Pointer::new(
        Address::symbolic(Variable(916_211)),
        ProgramType::UInt8Pointer,
    );
    let target_address = Address::symbolic(Variable(916_212));
    let target = Pointer::new(target_address.clone(), ProgramType::UInt8Pointer).with_bounds(Some(
        SubobjectBounds::new(
            target_address.clone(),
            MachineOperandView::Shared(&int32_literal(4)),
        ),
    ));
    let shifted = source
        .clone()
        .with_address(source.address().offset_by_bytes(1));
    let ProgramValue::Pointer(actual) = TermRewrite::for_pointer_value_exact(&source, &target)
        .value(&ProgramValue::Pointer(shifted))
    else {
        panic!("pointer type")
    };
    assert_eq!(actual.address(), &target_address.offset_by_bytes(1));
    assert_eq!(actual.provenance(), target.provenance());
    assert_eq!(actual.bounds_owner(), target.bounds_owner());
    assert_eq!(actual.bounds(), target.bounds());

    let selected = source
        .clone()
        .with_bounds(Some(SubobjectBounds::new(
            source.address().offset_by_bytes(1),
            MachineOperandView::Shared(&int32_literal(1)),
        )))
        .with_address(source.address().offset_by_bytes(1));
    let ProgramValue::Pointer(narrowed) = TermRewrite::for_pointer_value_exact(&source, &target)
        .value(&ProgramValue::Pointer(selected))
    else {
        panic!("selected pointer type")
    };
    assert_eq!(
        narrowed.bounds(),
        Some(&SubobjectBounds::new(
            target_address.offset_by_bytes(1),
            MachineOperandView::Shared(&int32_literal(1))
        ))
    );

    let ProgramValue::Pointer(numeric) =
        TermRewrite::for_pointer_exact(source.address(), target.address())
            .value(&ProgramValue::Pointer(source.clone()))
    else {
        panic!("numeric pointer type")
    };
    assert_eq!(numeric.provenance(), source.provenance());
    assert_eq!(numeric.bounds_owner(), source.bounds_owner());
    assert_eq!(numeric.bounds(), source.bounds());
}

#[test]
fn displaced_program_argument_rewrite_inherits_known_replacement_bounds() {
    let parameter = |id| {
        Pointer::new(
            Address::new(
                AddressBase::ExternalArgument,
                scale_int32(int32_variable(id), 1),
            ),
            ProgramType::UInt8Pointer,
        )
    };
    let source = parameter(916_241);
    let base = parameter(916_242);
    let target = base.clone().with_bounds(Some(SubobjectBounds::new(
        base.address().clone(),
        MachineOperandView::Shared(&int32_literal(4)),
    )));
    let input = source
        .clone()
        .with_address(source.address().offset_by_bytes(1));
    let ProgramValue::Pointer(actual) =
        TermRewrite::for_pointer_value_exact(&source, &target).value(&ProgramValue::Pointer(input))
    else {
        panic!("pointer type")
    };
    assert_eq!(actual.bounds(), target.bounds());
    assert_eq!(actual.bounds_are_known(), target.bounds_are_known());
    assert_eq!(actual.bounds_owner(), target.bounds_owner());
}

#[test]
fn displaced_original_pointer_keeps_its_bounds_beside_a_view_equality() {
    let original = Pointer::new(
        Address::symbolic(Variable(916_251)),
        ProgramType::UInt8Pointer,
    );
    let other = Pointer::new(
        Address::symbolic(Variable(916_252)),
        ProgramType::UInt8Pointer,
    );
    let source_view = original
        .clone()
        .with_type(ProgramType::VoidPointer)
        .with_bounds_owner(None);
    let target_view = other
        .clone()
        .with_type(ProgramType::VoidPointer)
        .with_bounds_owner(None);
    let input = original
        .clone()
        .with_address(original.address().offset_by_bytes(3));
    let ProgramValue::Pointer(actual) =
        TermRewrite::for_pointer_value_exact(&source_view, &target_view)
            .value(&ProgramValue::Pointer(input))
    else {
        panic!("pointer type")
    };
    assert_eq!(actual.address(), &other.address().offset_by_bytes(3));
    assert_eq!(actual.program_type(), original.program_type());
    assert_eq!(actual.bounds_owner(), original.bounds_owner());
    assert_eq!(actual.bounds(), original.bounds());
}

#[test]
fn displaced_copy_keeps_a_domain_not_named_by_the_full_equality() {
    let numeric = Address::symbolic(Variable(916_261));
    let original = Pointer::new(numeric.clone(), ProgramType::UInt8Pointer).with_bounds(Some(
        SubobjectBounds::new(
            numeric.clone(),
            MachineOperandView::Shared(&int32_literal(4)),
        ),
    ));
    let memory = intern_memory(SymbolicMemory::new());
    let source = Pointer::from_read(
        numeric.clone(),
        ProgramType::UInt8Pointer,
        &memory,
        &Address::symbolic(Variable(916_263)),
    );
    let target = Pointer::new(
        Address::symbolic(Variable(916_262)),
        ProgramType::UInt8Pointer,
    );
    let input = original.clone().with_address(numeric.offset_by_bytes(1));
    let ProgramValue::Pointer(actual) =
        TermRewrite::for_pointer_value_exact(&source, &target).value(&ProgramValue::Pointer(input))
    else {
        panic!("pointer type")
    };
    assert_eq!(actual.address(), &target.address().offset_by_bytes(1));
    assert_eq!(actual.provenance(), original.provenance());
    assert_eq!(actual.bounds_owner(), original.bounds_owner());
    assert_eq!(
        actual.bounds(),
        Some(&SubobjectBounds::new(
            target.address().clone(),
            MachineOperandView::Shared(&int32_literal(4))
        ))
    );
}

#[test]
fn rewriting_integer_address_zero_keeps_canonical_null_and_displacement() {
    let _session = VerificationSession::enter();
    let word = uint64_var(Variable(911));
    let bits = machine_binary(
        MachineIntegerType::UInt64,
        MachineBinaryOp::BitwiseAnd,
        word.clone(),
        uint64_literal(!3),
    );
    for value in [0, 1, 2, 3, 4, 5, u64::MAX] {
        for displacement in [0, 8] {
            let mut input = Address::from_integer_address(MachineOperandView::Shared(&bits))
                .expect("numeric test address");
            input.set_offset(AddressOffset::constant(displacement));
            let replacement = uint64_literal(value);
            let mut rewrite = TermRewrite::for_bits(&word, &replacement);
            let output = rewrite.pointer(&input);
            assert_eq!(rewrite.refusal(), None);
            assert_eq!(output.offset, input.offset);
            if value < 4 {
                assert_eq!(output.base, Address::null().base);
            } else {
                assert_ne!(output.base, Address::null().base);
                let AddressBase::PureFunctionApplication(application) = output.base.clone() else {
                    panic!("a nonzero integer must retain its opaque address")
                };
                let word = application.integer_address_operand().unwrap();
                assert_eq!(
                    word.written_machine_leaf(),
                    Some(WrittenMachineLeaf::Literal(
                        MachineIntegerType::UInt64,
                        u128::from(value & !3),
                    )),
                );
                assert!(!word.has_written_machine_output());
            }
        }
    }
}

#[test]
fn reconstructed_pointer_substitution_keeps_its_selected_read_cold() {
    use crate::kernel::eval::{capture_load_variable_registry, restore_load_variable_registry};

    let _session = VerificationSession::enter();
    let unregistered = capture_load_variable_registry();
    let memory = SymbolicMemory::new();
    let point = ProgramPoint::starting_at(&memory).for_exact_read();
    let source = Address::symbolic(Variable(916_264));
    let target = Address::symbolic(Variable(916_265));
    let read = KernelMemoryRead::at(point.clone(), &source).written_read(LoadKind::Bits64);
    let address = Address::from_registered_word_address(
        RetainedUInt64::from_read(read.clone()).expect("registered word"),
    )
    .offset_by_bytes(8);
    let exports = KernelTermExport::machine_export_count();
    let mut rewrite = TermRewrite::for_pointer_exact(&source, &target);
    let output = rewrite.pointer(&address);
    assert_eq!(rewrite.refusal(), None);
    assert_eq!(output.offset, address.offset);

    let AddressBase::PureFunctionApplication(application) = &output.base else {
        panic!("expected reconstructed address");
    };
    let word = application.integer_address_operand().unwrap();
    let (format, selected) = word.written_machine_read().expect("rewritten read");
    let (selected_point, selected_cell, kind) = selected.written_read_parts();
    assert_eq!(format, MachineIntegerType::UInt64);
    assert_eq!(kind, LoadKind::Bits64);
    assert_eq!(selected_cell, &target);
    assert!(selected_point.written_read_key() == point.written_read_key());
    assert!(!word.has_written_machine_output());
    assert_eq!(KernelTermExport::machine_export_count(), exports);

    restore_load_variable_registry(&unregistered);
    assert!(!selected.is_registered());
    let mut rewrite = TermRewrite::for_pointer_exact(&source, &target);
    assert_eq!(rewrite.pointer(&output), output);
    assert!(rewrite.refusal().is_some());
    assert!(!word.has_written_machine_output());
}

#[test]
fn exact_displacement_replacement_keeps_the_retained_offset() {
    let _session = VerificationSession::enter();
    let index = SharedMachineIntegerTerm::from_shared(
        MachineIntegerType::UInt64,
        uint64_var(Variable(1008337)),
    )
    .unwrap();
    let from = AddressOffset::int64_scaled(index, 8, true);
    let to = AddressOffset::raw_add(from.clone(), AddressOffset::constant(16));
    let displacement = |left| AddressOffset::raw_add(left, AddressOffset::constant(40));
    let input = StoredPointerOffset::from_written(&(displacement(from.clone())).clone());
    let expected = StoredPointerOffset::from_written(&(displacement(to.clone())).clone());
    let (from_offset, to_offset) = (from.clone(), to.clone());
    let mut rewrite = TermRewrite::for_pointer_offset_exact(&from_offset, &to_offset);
    let output = rewrite.contract_offset(&input);
    assert!(rewrite.changed);
    assert!(!input.has_cached_native_offset());
    assert!(!output.has_cached_native_offset());
    assert_eq!(output, expected);
    assert!(!output.has_cached_native_offset());
}
