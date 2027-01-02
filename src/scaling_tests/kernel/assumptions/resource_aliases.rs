#[test]
fn read_validity_misses_do_not_walk_pointer_aliases() {
    let mut samples = Vec::new();
    for size in [8u64, 32, 128] {
        let _session = crate::kernel::VerificationSession::enter();
        let base = Address::symbolic(Variable(880_000));
        let mut context = PureFactContext::new();
        for index in 0..size {
            context
                .equality_graph
                .add_equality(&base, &Address::symbolic(Variable(880_001 + index)));
        }
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..4 {
                assert!(!context.has_memory_read_defined_evidence(
                    &SymbolicMemory::new(),
                    &Default::default(),
                    &base,
                    ProgramType::Int32
                ));
            }
        });
        samples.push(work);
    }
    eprintln!("read validity alias misses: {samples:?}");
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 32),
        "{samples:?}"
    );
}

#[test]
fn kept_frame_misses_do_not_walk_aliases_or_unrelated_ranges() {
    for aliases in [false, true] {
        let mut samples = Vec::new();
        for size in [8u64, 32, 128] {
            let _session = crate::kernel::VerificationSession::enter();
            let pointer = |id| {
                Address::new(
                    AddressBase::ExternalArgument,
                    AddressOffset::variable(Variable(890_000 + id)),
                )
            };
            let query = pointer(0);
            let mut context = PureFactContext::new();
            let mut ranges = ResourceContext::new();
            for index in 1..=size {
                if aliases {
                    context = context.assume_condition_field(
                        StoredConditionTerm::address_equal(&query.clone(), &pointer(index)),
                        true,
                    );
                } else {
                    ranges = ranges.unchecked_with_fact(ResourceFact::own_memory(
                        crate::kernel::test_terms::int32_literal_range(pointer(index), 0, 4),
                    ));
                }
            }
            if aliases {
                ranges = ranges.unchecked_with_fact(ResourceFact::own_memory(
                    crate::kernel::test_terms::int32_literal_range(pointer(1000), 0, 4),
                ));
            }
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                for _ in 0..4 {
                    assert!(
                        context
                            .kept_range_holding_access(&ranges, || Some(context.clone()), &query, 4)
                            .is_none()
                    );
                }
            });
            samples.push(work);
        }
        eprintln!("kept frame aliases={aliases}: {samples:?}");
        assert!(
            samples.iter().all(|work| *work <= samples[0] + 32),
            "{samples:?}"
        );
    }
}

#[test]
fn selected_read_validity_and_kept_frames_ignore_large_alias_classes() {
    let mut samples = Vec::new();
    for size in [8u64, 32, 128] {
        let _session = crate::kernel::VerificationSession::enter();
        let source = Address::new(AddressBase::Heap(900_000), AddressOffset::constant(0));
        let field = source.offset_by_bytes(4);
        let memory = SymbolicMemory::new()
            .with_heap_allocation_claim(source.clone(), AllocationSize::int32(16))
            .unwrap();
        let mut context =
            PureFactContext::new().assume_proposition(Proposition::MemoryReadDefined {
                point: Default::default(),
                at: None,
                memory: memory.clone(),
                pointer: field.clone(),
                value_type: ProgramType::Int32,
            });
        let mut query = source.clone();
        for index in 0..size {
            query = Address::symbolic(Variable(900_001 + index));
            context = context.assume_condition_field(
                StoredConditionTerm::address_equal(&source.clone(), &query.clone()),
                true,
            );
            context = context.assume_proposition(Proposition::MemoryReadDefined {
                point: Default::default(),
                at: None,
                memory: memory.clone(),
                pointer: Address::symbolic(Variable(910_000 + index)),
                value_type: ProgramType::Int32,
            });
        }
        let ranges = ResourceContext::new_with_equalities(&context).unchecked_with_fact(
            ResourceFact::own_memory(crate::kernel::test_terms::int32_literal_range(source, 0, 4)),
        );
        let query = query.offset_by_bytes(4);
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..4 {
                assert!(context.has_memory_read_defined_evidence(
                    &memory,
                    &Default::default(),
                    &query,
                    ProgramType::Int32
                ));
                assert!(!context.has_memory_read_defined_evidence(
                    &memory,
                    &Default::default(),
                    &query,
                    ProgramType::UInt32
                ));
                assert!(
                    context
                        .kept_range_holding_access(&ranges, || None, &query, 4)
                        .is_some()
                );
                assert!(
                    context
                        .kept_range_holding_access(&ranges, || None, &query, 32)
                        .is_none()
                );
            }
        });
        samples.push(work);
    }
    eprintln!("selected resource alias hits and misses: {samples:?}");
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 32),
        "{samples:?}"
    );
}

#[test]
fn read_validity_state_buckets_keep_exact_hits_and_bounded_misses() {
    let mut samples = Vec::new();
    for size in [8u64, 32, 128] {
        let _session = crate::kernel::VerificationSession::enter();
        let source = Address::symbolic(Variable(920_000));
        let other = Address::symbolic(Variable(920_001));
        let mut memory = SymbolicMemory::new();
        let mut context = PureFactContext::new();
        for index in 0..size {
            memory = memory.store(
                other.clone(),
                crate::kernel::test_terms::int32_literal_value(index as u32),
            );
            context = context.assume_proposition(Proposition::MemoryReadDefined {
                point: Default::default(),
                at: None,
                memory: memory.clone(),
                pointer: source.clone(),
                value_type: ProgramType::Int32,
            });
        }
        let missing = SymbolicMemory::new();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..4 {
                assert!(context.has_memory_read_defined_evidence(
                    &memory,
                    &Default::default(),
                    &source,
                    ProgramType::Int32
                ));
                assert!(!context.has_memory_read_defined_evidence(
                    &missing,
                    &Default::default(),
                    &source,
                    ProgramType::Int32
                ));
            }
        });
        samples.push(work);
    }
    eprintln!("read validity state buckets: {samples:?}");
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 32),
        "{samples:?}"
    );
}

#[test]
fn folded_overlap_selects_one_containment_by_byte_range() {
    use crate::kernel::test_terms::{int32_literal_range, int32_pointer};
    for same_block in [true, false] {
        let samples = [8u32, 32, 128].map(|size| {
            let _session = crate::kernel::VerificationSession::enter();
            let base = Address::symbolic(Variable(891_000));
            let mut context = PureFactContext::new();
            let mut frame = ResourceContext::new();
            for index in 0..size {
                let address = if same_block {
                    base.clone()
                } else {
                    Address::symbolic(Variable(891_000 + u64::from(index)))
                };
                let parent = Resource::Composite {
                    name: format!("part{index}"),
                    arguments: vec![crate::kernel::AlgebraicValue::Program(int32_pointer(
                        address.clone(),
                    ))]
                    .into(),
                };
                frame = frame.unchecked_with_fact(ResourceFact::own(parent.clone()));
                context = context.assume_proposition(Proposition::ResourceContains {
                    parent: Box::new(parent),
                    child: Box::new(Resource::Memory(int32_literal_range(
                        address,
                        2 * index,
                        2 * index + 2,
                    ))),
                });
            }
            let hit = int32_literal_range(base.clone(), 1, 2);
            let miss = int32_literal_range(base, 2 * size, 2 * size + 1);
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                assert!(context.held_container_overlaps(&frame, &hit));
                assert!(!context.held_container_overlaps(&frame, &miss));
                assert!(!context.held_container_overlaps(&ResourceContext::new(), &hit));
            });
            work
        });
        assert!(
            samples.iter().all(|work| *work <= samples[0] + 32),
            "{samples:?}"
        );
    }
}

#[test]
fn folded_return_boundary_is_prepared_before_the_call() {
    use crate::kernel::test_terms::int32_pointer;
    for same_block in [true, false] {
        let samples = [8u64, 32, 128].map(|size| {
            let _session = crate::kernel::VerificationSession::enter();
            let base = Address::symbolic(Variable(892_000));
            let owner = |i| {
                let pointer = if same_block {
                    base.clone()
                } else {
                    Address::symbolic(Variable(892_000 + i))
                };
                ResourceFact::own(Resource::Composite {
                    name: format!("piece{i}"),
                    arguments: vec![crate::kernel::AlgebraicValue::Program(int32_pointer(
                        pointer,
                    ))]
                    .into(),
                })
            };
            let frame = ResourceContext::new().unchecked_with_facts((0..size).map(owner));
            let (boundary, work) = crate::instrumentation::measure_deterministic_work(|| {
                frame.folded_boundary(&base.base).unwrap()
            });
            assert_eq!(matches!(boundary, Resource::Star(_)), same_block);
            let removed = frame
                .clone()
                .without_exact_representation(&owner(0))
                .unwrap();
            assert_eq!(removed.folded_boundary(&base.base).is_some(), same_block);
            assert_eq!(frame.folded_boundary(&base.base), Some(boundary));
            work
        });
        assert!(
            samples.iter().all(|work| *work <= samples[0] + 16),
            "{samples:?}"
        );
    }
}
