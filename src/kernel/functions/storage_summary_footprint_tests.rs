use super::*;

fn outside(owned: Vec<MemoryRange>, required: MemoryRange) -> Vec<StorageWriteOutsideFootprint> {
    let function = ProgramFunction::new(
        ProgramType::Int32,
        "caller",
        Vec::new(),
        program_return(crate::kernel::program_expression::int32_literal(0)),
    );
    let writes = crate::kernel::RecordedWrites {
        ranges: vec![(
            required,
            crate::kernel::intern_memory(SymbolicMemory::new()),
        )],
        ..Default::default()
    };
    let projection = FunctionMemoryEffectProjection {
        ranges: owned,
        evidence_facts: ExecutionFacts::new(),
        range_sources: Vec::new(),
        consumed_ranges: Vec::new(),
    };
    storage_writes_outside_owned_footprint(
        &function,
        &ExecutionState::new(),
        &writes,
        &PureFactContext::new(),
        None,
        Some(&projection),
    )
    .unwrap()
    .unwrap()
}

#[test]
fn joined_storage_uses_the_alias_of_its_own_branch_only() {
    let _session = crate::kernel::VerificationSession::enter();
    let base = SymbolicMemory::global_pointer("pair");
    let alias = Address::symbolic(crate::kernel::Variable(990_004));
    let memory = SymbolicMemory::new().with_uninitialized_block(base.base.clone(), 8);
    let bare = PureFactContext::new();
    let branch = bare.clone().assume_condition_field(
        crate::kernel::StoredConditionTerm::address_equal(&alias, &base),
        true,
    );
    let range = crate::kernel::test_terms::int32_literal_range;
    let owned = [range(alias, 0, 1), range(base.clone(), 1, 2)];
    let whole = range(base.clone(), 0, 2);
    let joined = JoinedFootprint::new(&owned, &memory, &branch);
    assert!(joined.covers(&whole));
    assert!(!joined.covers(&range(base, 0, 3)));
    assert!(!JoinedFootprint::new(&owned, &memory, &bare).covers(&whole));
}

#[test]
fn storage_summary_combines_adjacent_owned_fields() {
    for base in [
        SymbolicMemory::global_pointer("pair"),
        SymbolicMemory::static_pointer("caller", "pair"),
    ] {
        let left = crate::kernel::test_terms::int32_width_range(base.clone(), 0, 1, 8);
        let right = crate::kernel::test_terms::int32_width_range(base.offset_by_bytes(8), 0, 1, 8);
        let required = crate::kernel::test_terms::int32_literal_range(base.clone(), 0, 4);
        assert!(outside(vec![left.clone(), right.clone()], required.clone()).is_empty());
        assert!(outside(vec![right, left], required).is_empty());
        let interior = crate::kernel::test_terms::int32_literal_range(base.clone(), 1, 3);
        let owned = crate::kernel::test_terms::int32_width_range(base, 0, 2, 8);
        assert!(outside(vec![owned], interior).is_empty());
    }
}

#[test]
fn storage_summary_does_not_fill_gaps_or_cross_storage_blocks() {
    let base = SymbolicMemory::global_pointer("pair");
    let left = crate::kernel::test_terms::int32_width_range(base.clone(), 0, 1, 8);
    let right = crate::kernel::test_terms::int32_width_range(base.offset_by_bytes(8), 0, 1, 8);
    let required = crate::kernel::test_terms::int32_literal_range(base.clone(), 0, 4);
    let suffix = crate::kernel::test_terms::int32_literal_range(base.offset_by_bytes(12), 0, 1);
    let other = crate::kernel::test_terms::int32_width_range(
        SymbolicMemory::global_pointer("other"),
        0,
        1,
        8,
    );
    for owned in [
        vec![],
        vec![left.clone()],
        vec![left.clone(), left.clone()],
        vec![left.clone(), left.clone(), suffix],
        vec![left.clone(), other],
    ] {
        assert_eq!(outside(owned, required.clone()).len(), 1);
    }
    let larger = crate::kernel::test_terms::int32_literal_range(base, 0, 5);
    assert_eq!(outside(vec![left, right], larger).len(), 1);
}
