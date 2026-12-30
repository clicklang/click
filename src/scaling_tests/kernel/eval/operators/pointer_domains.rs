#[test]
fn known_domains_do_not_readmit_unrelated_path_facts() {
    for count in [0u64, 16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let opaque = Pointer::new(
            Address::symbolic(Variable(1013300)),
            ProgramType::Int32.ptr(),
        );
        let root = opaque.clone().with_root_bounds();
        let cached = PureFactContext::new().assume_condition_field(
            StoredConditionTerm::reduced_pointer_equal(&opaque.clone(), &root.clone()),
            true,
        );
        for (pointer, context) in [(root, PureFactContext::new()), (opaque, cached)] {
            let facts: ExecutionFacts = (0..count)
                .map(|i| {
                    ExecutionPureFact::new(Proposition::condition_is(
                        crate::kernel::StoredConditionTerm::variable(Variable(1013400 + i)),
                        true,
                    ))
                })
                .collect::<Vec<_>>()
                .into();
            let state = ExecutionState::new();
            let before = crate::kernel::reasoning::path_facts::context_rebuild_entries();
            let (paths, work) = crate::instrumentation::measure_deterministic_work(|| {
                assert!(
                    subobject_access_refusal(pointer.address(), &pointer, 4, &facts, &[], &context)
                        .is_none()
                );
                assert!(
                    subobject_formation_guards(
                        &pointer,
                        &pointer.address().offset_by_bytes(4),
                        &facts,
                        &[],
                        &context,
                        &state
                    )
                    .is_ok()
                );
                subobject_paths(pointer, 4, facts, Vec::new(), &context, &state)
            });
            assert_eq!(
                crate::kernel::reasoning::path_facts::context_rebuild_entries() - before,
                0,
                "readmitted unrelated path facts at count={count}"
            );
            assert!(work <= 32, "count={count}, work={work}");
            assert_eq!(paths.len(), 1);
            assert!(matches!(paths[0].outcome, ExpressionOutcome::Value(_)));
            assert_eq!(paths[0].facts.len(), count as usize);
        }
        // An unresolved domain is also a read-only miss. Access authority is
        // checked separately, using the context the caller already prepared.
        let unknown = Pointer::new(
            Address::symbolic(Variable(1013700)),
            ProgramType::Int32.ptr(),
        );
        let context = PureFactContext::new();
        let facts: ExecutionFacts = (0..count)
            .map(|i| {
                ExecutionPureFact::new(Proposition::condition_is(
                    crate::kernel::StoredConditionTerm::variable(Variable(1013800 + i)),
                    true,
                ))
            })
            .collect::<Vec<_>>()
            .into();
        let before = crate::kernel::reasoning::path_facts::context_rebuild_entries();
        let (refusal, work) = crate::instrumentation::measure_deterministic_work(|| {
            subobject_access_refusal(unknown.address(), &unknown, 4, &facts, &[], &context)
        });
        assert!(refusal.is_none());
        assert_eq!(
            crate::kernel::reasoning::path_facts::context_rebuild_entries() - before,
            0
        );
        assert!(work <= 32, "opaque miss: count={count}, work={work}");
    }
}

/// A claimed member is held to its own block by one lookup of the block's
/// size, however many other allocations and facts the state has.
#[test]
fn member_claims_read_only_their_own_block() {
    for (bytes, holds) in [(28u32, true), (8, false)] {
        let samples = [8u64, 32, 128, 512].map(|size| {
            let _session = crate::kernel::VerificationSession::enter();
            let block = |index: u64| AddressBase::Heap(996_000 + index);
            let mut memory = crate::kernel::SymbolicMemory::new().with_block(block(0), bytes);
            let mut context = PureFactContext::new();
            for index in 1..=size {
                memory = memory.with_block(block(index), 4u32);
                context = context.assume_condition_field(
                    StoredConditionTerm::variable(Variable(996_000 + index)),
                    true,
                );
            }
            let state = ExecutionState::new().with_memory(memory);
            let context = context.claim_member_coverage();
            let address = Address::new(block(0), AddressOffset::constant(4));
            let member = Pointer::new(address, ProgramType::Int32.ptr()).with_root_bounds();
            let (paths, work) = crate::instrumentation::measure_deterministic_work(|| {
                subobject_paths(
                    member,
                    24,
                    ExecutionFacts::new(),
                    Vec::new(),
                    &context,
                    &state,
                )
            });
            assert_eq!(paths.len(), 1);
            assert_eq!(paths[0].obligations.is_empty(), holds, "size={size}");
            work
        });
        assert!(
            samples.iter().all(|work| *work <= samples[0] + 16),
            "bytes={bytes}: {samples:?}"
        );
    }
}

/// Bounds an equality gave are checked against the evidence of their own
/// object, however many other objects have claims of their own.
#[test]
fn bounds_from_an_equality_read_only_their_own_evidence() {
    for shown in [true, false] {
        let samples = [8u64, 32, 128, 512].map(|size| {
            let _session = crate::kernel::VerificationSession::enter();
            let object = |index: u64| {
                Pointer::new(
                    Address::symbolic(Variable(1_014_000 + index)),
                    ProgramType::Int32.ptr(),
                )
            };
            let member = |object: &Pointer| {
                object
                    .clone()
                    .with_address(object.address().offset_by_bytes(4))
            };
            let mut facts = PureFactContext::new();
            for index in 2..size + 2 {
                facts =
                    facts.assume_proposition(member_coverage(&member(&object(index)), 24).unwrap());
            }
            let owner = object(0);
            let value = object(1);
            let selected = member(&owner);
            if shown {
                facts = facts.assume_proposition(member_coverage(&selected, 24).unwrap());
            }
            let bounds = SubobjectBounds::constant(selected.address().clone(), 24);
            facts = facts.assume_condition_field(
                StoredConditionTerm::reduced_pointer_equal(
                    &value.clone(),
                    &selected.with_bounds(Some(bounds)),
                ),
                true,
            );
            let state = ExecutionState::new();
            let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
                subobject_formation_guards(
                    &value,
                    &value.address().offset_by_bytes(24),
                    &ExecutionFacts::new(),
                    &[],
                    &facts,
                    &state,
                )
            });
            assert_eq!(result.is_ok(), shown, "size={size}");
            work
        });
        assert!(
            samples.iter().all(|work| *work <= samples[0] + 16),
            "shown={shown}: {samples:?}"
        );
    }
}
