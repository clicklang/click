use super::*;
use crate::kernel::*;

fn boxed_definition() -> CompositeResourceDefinition {
    CompositeResourceDefinition::new(
        "boxed",
        vec![program_parameter("p", ProgramType::Int32Pointer)],
        None,
        false,
        vec![ResourceSpec::owned_memory(MemorySegment::new(
            crate::kernel::program_expression::variable("p"),
            crate::kernel::program_expression::int32_literal(0),
            crate::kernel::program_expression::int32_literal(1),
        ))],
        vec![],
    )
}

/// A held composite whose body is argument-direct is kept by a call
/// without being opened: the recorded kept memory answers for its cell,
/// the checker's exact-range test finds the range it answered with, and
/// memory no held resource names is not kept.
#[test]
fn a_call_keeps_an_argument_direct_composites_memory_without_opening_it() {
    let _session = VerificationSession::enter();
    let boxed = boxed_definition();
    assert!(boxed.has_argument_direct_body());
    let object = |index: u64| Address::symbolic(Variable(781_000 + index));
    let residual = ResourceContext::new().unchecked_with_fact(ResourceFact::own_composite(
        "boxed".into(),
        vec![ProgramValue::pointer(object(1))],
    ));
    let memory = SymbolicMemory::new().store(object(1), int32(5));
    let assumptions = PureFactContext::new();
    let kept = call_kept_ownership(&residual, &[boxed].into(), &assumptions);
    assert!(
        kept.opened_resources_for_test().is_empty(),
        "an argument-direct composite is not opened at the call"
    );
    let written = crate::kernel::test_terms::int32_literal_range(object(2), 0, 1);
    let after =
        memory.with_call_memory_havoc(Variable(781_100), &[written], &assumptions, Some(&kept));
    let recorded = CallKeptRanges::recorded_on(&after).expect("kept memory is recorded");
    let range = recorded
        .range_holding(&assumptions, None, &object(1), 4)
        .expect("the composite's cell is kept by the caller");
    assert!(recorded.contains_range(&range));
    assert!(!recorded.holds_access(&object(3), 4, &assumptions));
    assert_eq!(
        recorded.diagnostic_ranges().facts().len(),
        1,
        "diagnostics still list the composite's range"
    );
}

/// Original flat ownership only excludes unchanged composite owners. Newly
/// packaged composites, retained flat fragments, and overlapping views must
/// keep their ordinary positive answers.
#[test]
fn caller_flat_exclusions_keep_new_composites_fragments_and_views() {
    let _session = VerificationSession::enter();
    let object = |index| {
        Address::new(
            AddressBase::ExternalArgument,
            AddressOffset::scale_int32(OldMachineTerm::var(Variable(index)), 4),
        )
    };
    let cell = object(783_901);
    let other = object(783_902);
    let range = |base: Address, start, end| {
        MemoryRange::new_with_element_width(
            base,
            crate::kernel::MachineOperandView::Old(&start),
            crate::kernel::MachineOperandView::Old(&end),
            4,
        )
    };
    let flat = range(cell.clone(), 0u32.into(), 3u32.into());
    let boxed = |base: Address| {
        ResourceFact::own_composite("boxed".into(), vec![ProgramValue::pointer(base)])
    };
    let original = ResourceContext::new()
        .unchecked_with_fact(ResourceFact::own_memory(flat.clone()))
        .unchecked_with_fact(boxed(other));
    let assumptions = PureFactContext::new();
    let memory = SymbolicMemory::new();
    let record = |original: &ResourceContext, residual: &ResourceContext| {
        let kept = call_kept_ownership(residual, &[boxed_definition()].into(), &assumptions)
            .with_caller_before_transfer(original);
        let after = memory.clone().with_call_memory_havoc(
            Variable(783_910),
            std::slice::from_ref(&flat),
            &assumptions,
            Some(&kept),
        );
        CallKeptRanges::recorded_on(&after).unwrap()
    };
    let repackaged = ResourceContext::new().unchecked_with_fact(boxed(cell.clone()));
    let kept = record(&original, &repackaged);
    assert!(
        kept.holds_access(&cell, 4, &assumptions),
        "a new residual composite can protect the original flat cell"
    );
    assert_eq!(
        kept.diagnostic_ranges().facts().len(),
        1,
        "original owners are exclusion hints, not kept ranges"
    );
    assert!(!kept.holds_access(
        &cell.offset_by_elements(crate::kernel::MachineOperandView::Old(&1u32.into()), 4),
        4,
        &assumptions
    ));

    let right = cell.offset_by_elements(crate::kernel::MachineOperandView::Old(&2u32.into()), 4);
    let fragments = ResourceContext::new().unchecked_with_fact(ResourceFact::own_memory(range(
        cell.clone(),
        2u32.into(),
        3u32.into(),
    )));
    assert!(
        record(&original, &fragments).holds_access(&right, 4, &assumptions),
        "a retained flat fragment wins before composite exclusion"
    );

    let zero = repackaged
        .clone()
        .unchecked_with_fact(ResourceFact::own_quantity(
            Resource::Memory(flat.clone()),
            0u32,
        ));
    assert!(
        record(&zero, &repackaged).holds_access(&cell, 4, &assumptions),
        "a zero quantity must not exclude a composite owner"
    );

    let viewed = repackaged
        .clone()
        .unchecked_with_fact(ResourceFact::view_memory(flat.clone()));
    assert!(
        record(&viewed, &repackaged).holds_access(&cell, 4, &assumptions),
        "a view must not exclude its composite owner"
    );
}

#[test]
fn retained_membership_does_not_preserve_the_shared_body_across_a_call() {
    let _session = VerificationSession::enter();
    for wrapper_kind in 0..3 {
        let pointer = |name: &str| Address::new(name.into(), AddressOffset::constant(0));
        let shared = pointer("shared-counter");
        let private = pointer("private-cell");
        let range = |pointer: &Address| {
            crate::kernel::test_terms::int32_literal_range(pointer.clone(), 0, 1)
        };
        let memory_spec = |name: &str| {
            ResourceSpec::owned_memory(MemorySegment::new(
                crate::kernel::program_expression::variable(name),
                crate::kernel::program_expression::int32_literal(0),
                crate::kernel::program_expression::int32_literal(1),
            ))
        };
        let population = CompositeResourceDefinition::authority_control(
            "remaining",
            vec![program_parameter("p", ProgramType::Int32Pointer)],
            None,
            vec![memory_spec("p")],
            vec![],
        );
        let schema = ResourceFieldSchema::new(vec![(
            "tag".into(),
            ResourceFieldType::Program(ProgramType::Int32),
        )])
        .unwrap();
        let wrapper = CompositeResourceDefinition::new(
            "wrapper",
            vec![
                program_parameter("p", ProgramType::Int32Pointer),
                program_parameter("q", ProgramType::Int32Pointer),
            ],
            None,
            false,
            vec![
                ResourceSpec::composite(
                    ResourceAccessMode::Own,
                    "remaining".into(),
                    vec![crate::kernel::program_expression::variable("p")],
                    vec![ProgramType::Int32Pointer],
                ),
                memory_spec("q"),
            ],
            vec![],
        )
        .with_instance_schema((wrapper_kind == 2).then_some(schema.clone()));
        let mut residual = ResourceContext::new();
        let head = match wrapper_kind {
            0 => {
                residual = residual.unchecked_with_fact(ResourceFact::own_memory(range(&private)));
                ResourceFact::own_composite(
                    "remaining".into(),
                    vec![ProgramValue::pointer(shared.clone())],
                )
            }
            1 => ResourceFact::own_composite(
                "wrapper".into(),
                vec![
                    ProgramValue::pointer(shared.clone()),
                    ProgramValue::pointer(private.clone()),
                ],
            ),
            _ => ResourceFact::own(Resource::Instance(
                ResourceInstance::new(
                    InstanceId::from_variable(Variable(780_100)),
                    "wrapper".into(),
                    vec![
                        ProgramValue::pointer(shared.clone()).into(),
                        ProgramValue::pointer(private.clone()).into(),
                    ]
                    .into(),
                    schema,
                    vec![int32(0).into()].into(),
                )
                .unwrap(),
            )),
        };
        residual = residual.unchecked_with_fact(head);
        let base = SymbolicMemory::new()
            .with_block("shared-counter", 4)
            .with_block("private-cell", 4);
        let load_in = |memory: &SymbolicMemory| {
            OldMachineTerm::read_named(
                ProgramPoint::at(&(crate::kernel::intern_memory_ref(memory))),
                Box::new(shared.clone()),
                crate::kernel::LoadKind::Int32,
            )
        };
        let (old_name, _) = crate::kernel::eval::load_variable_for_term(&load_in(&base)).unwrap();
        let before = base
            .store(
                shared.clone(),
                crate::kernel::int32(crate::kernel::StoredMachineTerm::variable(
                    crate::kernel::MachineIntegerType::Int32,
                    old_name,
                )),
            )
            .store(private.clone(), int32(7));
        let assumptions = PureFactContext::new().assume_condition_field(
            StoredConditionTerm::int32_equal(
                OldMachineTerm::var(old_name),
                OldMachineTerm::constant(0),
            ),
            true,
        );
        let kept = call_kept_ownership(&residual, &[population, wrapper].into(), &assumptions);
        let after = before.clone().with_call_memory_havoc(
            Variable(780_101 + wrapper_kind),
            &[range(&shared), range(&private)],
            &assumptions,
            Some(&kept),
        );
        assert!(
            !after.cells.contains_key(&shared),
            "membership must not preserve the shared counter (wrapper {wrapper_kind})"
        );
        let same_load = |pointer: &Address| {
            checked_atomic_load_equality(
                &OldMachineTerm::read_named(
                    ProgramPoint::at(&(intern_memory_ref(&before))),
                    Box::new(pointer.clone()),
                    crate::kernel::LoadKind::Int32,
                ),
                &OldMachineTerm::read_named(
                    ProgramPoint::at(&(intern_memory_ref(&after))),
                    Box::new(pointer.clone()),
                    crate::kernel::LoadKind::Int32,
                ),
            )
        };
        let recorded = CallKeptRanges::recorded_on(&after);
        if wrapper_kind != 0 {
            assert!(
                !recorded.is_some_and(|frame| frame.holds_access(&private, 4, &assumptions)
                    || frame.holds_access(&shared, 4, &assumptions)),
                "nested composites and field-bearing instances stay opaque"
            );
        } else {
            let recorded = recorded.expect("flat caller custody");
            assert!(recorded.holds_access(&private, 4, &assumptions));
            assert!(!recorded.holds_access(&shared, 4, &assumptions));
        }
        assert!(
            !same_load(&shared),
            "membership cannot certify shared-body load equality across a call (wrapper {wrapper_kind})"
        );
        let (new_name, _) = crate::kernel::eval::load_variable_for_term(&load_in(&after)).unwrap();
        assert_ne!(
            new_name, old_name,
            "a population mutation must get a fresh load identity"
        );
        let post_facts = assumptions.assume_condition_field(
            StoredConditionTerm::int32_equal(
                OldMachineTerm::var(new_name),
                OldMachineTerm::constant(1),
            ),
            true,
        );
        assert!(
            !post_facts
                .equality_graph
                .are_int32_equal(&OldMachineTerm::constant(0), &OldMachineTerm::constant(1),),
            "the old and new invariants must not imply zero equals one"
        );
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/functions/counted_membership_framing_tests.rs");
}
