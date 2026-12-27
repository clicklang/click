use super::*;

fn memory_range(base: u32, end: u32) -> MemoryRange {
    crate::kernel::test_terms::int32_literal_range(
        Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0)),
        base,
        end,
    )
}

#[test]
fn loop_havoc_requires_a_checked_set_disjoint_from_active_borrows() {
    let escrow = ResourceFact::own_memory(memory_range(0, 1));
    let support = ResourceContext::new()
        .unchecked_with_fact(escrow.clone())
        .unique_owned_occurrence_for_fact(&escrow)
        .expect("the test escrow has one backing occurrence")
        .0;
    let ledger = super::super::borrows::BorrowLedger::new();
    let owner = ledger.fresh_participant().unwrap();
    let opening = ledger.lend(owner, owner, support, escrow).unwrap();
    let ledger = ledger.apply(&opening.transition).unwrap();

    let owned = ResourceContext::new()
        .unchecked_with_fact(ResourceFact::own_memory(memory_range(2, 3)))
        .unchecked_with_fact(ResourceFact::own_memory(memory_range(4, 5)));
    assert!(loop_head_borrow_requirements(&ledger, None, &owned).is_err());
    // A body that may write memory no range names writes only what the
    // function owns, so every owner is separated from the borrow.
    let unnamed =
        loop_head_borrow_requirements(&ledger, Some(&[MemoryRange::unnamed_footprint()]), &owned)
            .unwrap();
    assert_eq!(unnamed.len(), 2);
    for (requirement, range) in unnamed.iter().zip([memory_range(2, 3), memory_range(4, 5)]) {
        assert!(requirement.requires_statement_entry());
        assert!(!requirement.is_assumable());
        assert_eq!(
            requirement.proposition(),
            &Proposition::ResourceSeparate {
                left: Box::new(Resource::Memory(range)),
                right: Box::new(Resource::Memory(memory_range(0, 1))),
            },
        );
    }
    let requirements = loop_head_borrow_requirements(
        &ledger,
        Some(&[memory_range(0, 1), memory_range(2, 3)]),
        &owned,
    )
    .unwrap();
    assert_eq!(requirements.len(), 2);
    for (requirement, range) in requirements
        .iter()
        .zip([memory_range(0, 1), memory_range(2, 3)])
    {
        assert!(requirement.requires_statement_entry());
        assert!(!requirement.is_assumable());
        assert_eq!(
            requirement.proposition(),
            &Proposition::ResourceSeparate {
                left: Box::new(Resource::Memory(range)),
                right: Box::new(Resource::Memory(memory_range(0, 1))),
            },
        );
    }
}

#[test]
fn owned_entry_footprint_names_memory_owners_and_refuses_unnameable_ones() {
    let empty = ResourceContext::new();
    assert_eq!(checked_owned_entry_footprint(&empty), Some(Vec::new()));

    let owned = ResourceFact::own_memory(memory_range(2, 3));
    let viewed = ResourceFact::view_memory(memory_range(0, 1));
    let memory_only = ResourceContext::new()
        .unchecked_with_fact(owned)
        .unchecked_with_fact(viewed);
    // A view lends no write authority, so it is not part of the footprint.
    assert_eq!(
        checked_owned_entry_footprint(&memory_only),
        Some(vec![memory_range(2, 3)])
    );

    // An owned resource whose bytes this level cannot enumerate leaves the
    // write set unknown, so the barrier stays closed rather than shrinking
    // to the memory owners that happen to be nameable.
    let folded = ResourceContext::new()
        .unchecked_with_fact(ResourceFact::own_memory(memory_range(2, 3)))
        .unchecked_with_fact(ResourceFact::own(Resource::Token {
            name: "tokens".to_string(),
            arguments: Vec::new().into(),
        }));
    assert_eq!(checked_owned_entry_footprint(&folded), None);
}

#[test]
fn restoring_a_loop_frame_retains_complete_pointer_reads_but_not_written_cells() {
    let _session = crate::kernel::VerificationSession::enter();
    let field = Pointer::new(
        Address::symbolic(Variable(916_200)),
        ProgramType::Int32.ptr(),
    );
    let data = Pointer::new(
        Address::symbolic(Variable(916_201)),
        ProgramType::Int32.ptr(),
    );
    let field_range = MemoryRange::from_pointer_value(
        &field,
        &crate::kernel::test_terms::int32_literal(0),
        &crate::kernel::test_terms::int32_literal(2),
        4,
    );
    let data_range = MemoryRange::from_pointer_value(
        &data,
        &crate::kernel::test_terms::int32_literal(0),
        &crate::kernel::test_terms::int32_literal(4),
        4,
    );
    let initial = SymbolicMemory::new();
    // Restore scalar cache cells covering one complete pointer.
    let memory = initial
        .materialize_symbolic_cell(field.address().clone(), ProgramType::Int32)
        .materialize_symbolic_cell(field.address().offset_by_bytes(4), ProgramType::Int32);
    let state = ExecutionState::new()
        .with_local("field", ProgramValue::Pointer(field.clone()))
        .with_local("data", ProgramValue::Pointer(data))
        .with_memory(memory)
        .with_resource_context(
            ResourceContext::new()
                .unchecked_with_fact(ResourceFact::own_memory(field_range.clone()))
                .unchecked_with_fact(ResourceFact::own_memory(data_range.clone())),
        );
    let assumptions = PureFactContext::new().assume_proposition(Proposition::ResourceSeparate {
        left: Box::new(
            crate::kernel::region_footprint::byte_resource(&Resource::Memory(field_range)).unwrap(),
        ),
        right: Box::new(
            crate::kernel::region_footprint::byte_resource(&Resource::Memory(data_range)).unwrap(),
        ),
    });
    let scalar = |value: u32| {
        ProgramExpression::value(crate::kernel::test_terms::int32_literal_value(value))
    };
    for (name, length, kept) in [("data", 4, true), ("field", 2, false)] {
        let spec = ResourceSpec::owned_memory(MemorySegment::new(
            ProgramExpression::Variable(name.into()),
            scalar(0),
            scalar(length),
        ));
        let effect = LoopEffectCheck::new_with_origin(
            LoopEffect::Mutable(vec![]),
            LoopEffectSpan::Whole,
            LoopEffectOrigin::DeclaredResource,
            None,
        );
        let body = ProgramStatement::Store {
            pointer: ProgramExpression::Variable(name.into()),
            value: scalar(1),
        };
        let head = prepare_loop_top_state(
            &state,
            &[effect],
            &[],
            &[spec],
            &crate::kernel::ExecutionEnvironment::new(),
            &Default::default(),
            &body,
            &assumptions,
            &mut ExecutionBudget::default(),
            &mut KernelVariableGenerator::fresh_for_execution(BTreeSet::new()),
        )
        .unwrap();
        assert!(head.resource_failures.is_empty());
        let preservation = crate::kernel::tests::explicit_frame_between(
            &state,
            &head.top,
            field.address(),
            ProgramType::Int32.ptr(),
            &assumptions,
        );
        assert_eq!(
            preservation.is_some(),
            kept,
            "only a field outside the loop's explicit write footprint is preserved"
        );
        if let Some((before, after, equality)) = preservation {
            let (ProgramValue::Pointer(before), ProgramValue::Pointer(after)) = (before, after)
            else {
                panic!("complete pointer observations");
            };
            assert!(
                assumptions
                    .clone()
                    .assume_proposition(equality)
                    .pointer_provenance_match(&before, &after)
            );
        }
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/loops/v10_tests.rs");
}
