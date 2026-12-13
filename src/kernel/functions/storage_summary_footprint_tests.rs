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
fn storage_summary_combines_adjacent_owned_fields() {
    for base in [
        SymbolicMemory::global_pointer("pair"),
        SymbolicMemory::static_pointer("caller", "pair"),
    ] {
        let left = MemoryRange::new_with_element_width(
            base.clone(),
            crate::kernel::MachineOperandView::Old(&0.into()),
            crate::kernel::MachineOperandView::Old(&1.into()),
            8,
        );
        let right = MemoryRange::new_with_element_width(
            base.offset_by_bytes(8),
            crate::kernel::MachineOperandView::Old(&0.into()),
            crate::kernel::MachineOperandView::Old(&1.into()),
            8,
        );
        let required = crate::kernel::test_terms::int32_literal_range(base.clone(), 0, 4);
        assert!(outside(vec![left.clone(), right.clone()], required.clone()).is_empty());
        assert!(outside(vec![right, left], required).is_empty());
        let interior = crate::kernel::test_terms::int32_literal_range(base.clone(), 1, 3);
        let owned = MemoryRange::new_with_element_width(
            base,
            crate::kernel::MachineOperandView::Old(&0.into()),
            crate::kernel::MachineOperandView::Old(&2.into()),
            8,
        );
        assert!(outside(vec![owned], interior).is_empty());
    }
}

#[test]
fn storage_summary_does_not_fill_gaps_or_cross_storage_blocks() {
    let base = SymbolicMemory::global_pointer("pair");
    let left = MemoryRange::new_with_element_width(
        base.clone(),
        crate::kernel::MachineOperandView::Old(&0.into()),
        crate::kernel::MachineOperandView::Old(&1.into()),
        8,
    );
    let right = MemoryRange::new_with_element_width(
        base.offset_by_bytes(8),
        crate::kernel::MachineOperandView::Old(&0.into()),
        crate::kernel::MachineOperandView::Old(&1.into()),
        8,
    );
    let required = crate::kernel::test_terms::int32_literal_range(base.clone(), 0, 4);
    let suffix = crate::kernel::test_terms::int32_literal_range(base.offset_by_bytes(12), 0, 1);
    let other = MemoryRange::new_with_element_width(
        SymbolicMemory::global_pointer("other"),
        crate::kernel::MachineOperandView::Old(&0.into()),
        crate::kernel::MachineOperandView::Old(&1.into()),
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
