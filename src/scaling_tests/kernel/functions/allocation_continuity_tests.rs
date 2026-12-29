// Scaling tests of `src/kernel/functions.rs` (module `allocation_continuity_tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;
use crate::kernel::test_terms as size_terms;

/// An allocating call beside N live objects the caller keeps folded
/// (`boxed(p_j)`, one heap block each) must not expand them: none can
/// expose, continue or be left stale by an allocation the call did not
/// consume.
#[test]
fn allocating_call_does_not_expand_the_callers_kept_objects() {
    let boxed = program_function(
        ProgramType::Void,
        "unused",
        vec![],
        program_return(program_void_value()),
    )
    .with_composite_resource_definitions(vec![CompositeResourceDefinition::new(
        "boxed",
        vec![program_parameter("p", ProgramType::Int32.ptr())],
        None,
        false,
        vec![ResourceSpec::owned_memory(MemorySegment::new(
            crate::kernel::program_expression::variable("p"),
            crate::kernel::program_expression::int32_literal(0),
            crate::kernel::program_expression::int32_literal(1),
        ))],
        vec![],
    )]);
    let interface = boxed.contract_interface();
    let heap = |id: u64| Address::new(AddressBase::Heap(id), AddressOffset::constant(0));
    let bytes = size_terms::int32_literal(4);
    let samples = [16, 64, 256]
        .into_iter()
        .map(|size| {
            let mut memory = SymbolicMemory::new();
            let mut kept = ResourceContext::new();
            for index in 0..size {
                let object = heap(931_000 + index as u64);
                memory = memory
                    .with_heap_allocation_claim(
                        object.clone(),
                        size_terms::int32_allocation_size(bytes.clone()),
                    )
                    .expect("a fresh live object");
                kept = kept.unchecked_with_fact(ResourceFact::own_composite(
                    "boxed".into(),
                    vec![crate::kernel::test_terms::int32_pointer(object)],
                ));
            }
            let created = heap(932_000);
            let output = ResourceContext::new().unchecked_with_fact(ResourceFact::own_allocation(
                created.clone(),
                size_terms::stored(bytes.clone()),
            ));
            let state = ExecutionState::new().with_memory(memory.clone());
            let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
                apply_verified_heap_allocation_delta(
                    &state,
                    &ResourceContext::new(),
                    &[],
                    &kept,
                    false,
                    &output,
                    interface,
                    &PureFactContext::new(),
                    &state,
                    &state,
                )
            });
            let VerifiedAllocationDelta {
                memory: after,
                retired_allocations: retired,
                ..
            } = result.expect("an allocating call");
            assert!(retired.is_empty());
            assert!(after.live_heap_block_size(&created).is_some());
            (size, work)
        })
        .collect::<Vec<_>>();
    assert!(
        samples
            .windows(2)
            .all(|pair| pair[1].1 <= pair[0].1.saturating_mul(2)),
        "an allocating call's delta grows with the caller's kept objects: {samples:?}"
    );
}

/// A verified free visits only the consumed allocation's block, even
/// when each retained folded object contains another allocation token.
#[test]
fn consuming_call_does_not_expand_unrelated_folded_allocations() {
    use crate::kernel::program_expression::{int32_literal, variable};

    let function = program_function(
        ProgramType::Void,
        "unused",
        vec![],
        program_return(program_void_value()),
    )
    .with_composite_resource_definitions(vec![CompositeResourceDefinition::new(
        "boxed_allocation",
        vec![program_parameter("p", ProgramType::Int32.ptr())],
        None,
        false,
        vec![
            ResourceSpec::owned_memory(MemorySegment::new(
                variable("p"),
                int32_literal(0),
                int32_literal(1),
            )),
            ResourceSpec::token(
                ResourceAccessMode::Own,
                ResourceFact::ALLOCATION_RESOURCE_NAME.into(),
                vec![variable("p"), int32_literal(4)],
                vec![ProgramType::Int32.ptr(), ProgramType::Int32],
            ),
        ],
        vec![],
    )]);
    let interface = function.contract_interface();
    let owner = ResourceSpec::composite(
        ResourceAccessMode::Own,
        "boxed_allocation".into(),
        vec![variable("p")],
        vec![ProgramType::Int32.ptr()],
    );
    let moving = function.clone().with_resource_summary(
        vec![owner.clone().with_intact_transfer().unwrap(), owner],
        vec![],
    );
    let heap = |id| Address::new(AddressBase::Heap(id), AddressOffset::constant(0));
    let consumed = heap(933_000);
    let bytes = size_terms::int32_literal(4);
    let input = ResourceContext::new().unchecked_with_fact(ResourceFact::own_allocation(
        consumed.clone(),
        size_terms::stored(bytes.clone()),
    ));
    let output = ResourceContext::new();
    let assumptions = PureFactContext::new();
    let allocation = |pointer| {
        ResourceFact::own_composite(
            "boxed_allocation".into(),
            vec![crate::kernel::test_terms::int32_pointer(pointer)],
        )
    };
    let mut samples = Vec::new();
    let mut moves = Vec::new();
    let mut openings = Vec::new();
    for size in [16, 64, 256] {
        let mut memory = SymbolicMemory::new();
        let mut kept = ResourceContext::new();
        for id in 0..=size {
            let object = heap(933_000 + id);
            memory = memory
                .with_heap_allocation_claim(
                    object.clone(),
                    size_terms::int32_allocation_size(bytes.clone()),
                )
                .expect("a fresh live object");
            if id != 0 {
                kept = kept.unchecked_with_fact(allocation(object));
            }
        }
        let state = ExecutionState::new().with_memory(memory.clone());
        let apply = |kept: &ResourceContext| {
            apply_verified_heap_allocation_delta(
                &state,
                &input,
                &[],
                kept,
                false,
                &output,
                interface,
                &assumptions,
                &state,
                &state,
            )
        };
        let (retired, work) = crate::instrumentation::measure_deterministic_work(|| apply(&kept));
        let retired = retired.expect("the caller kept only other allocations");
        assert_eq!(retired.retired_allocations.len(), 1);
        assert!(retired.memory.live_heap_block_size(&consumed).is_none());
        assert!(
            retired
                .memory
                .live_heap_block_size(&heap(933_001))
                .is_some()
        );
        samples.push((size, work));

        // Moving this composite into an opaque owner changes custody
        // only. The second clause has the same family and still retires.
        let check = |index| {
            let checked = CheckedResourceFact {
                fact: allocation(consumed.clone()),
                role: ResourceTransferRole::Consume,
                state_source: ResourceStateSource::Entry,
                clause_position: None,
                section_index: Some(index),
                selected_mutex_source: None,
                mutex_storage: None,
            };
            apply_verified_heap_allocation_delta(
                &state,
                &input,
                &[checked],
                &kept,
                false,
                &output,
                moving.contract_interface(),
                &assumptions,
                &state,
                &state,
            )
            .unwrap()
        };
        let (moved, work) = crate::instrumentation::measure_deterministic_work(|| check(0));
        assert!(moved.retired_allocations.is_empty());
        assert!(moved.memory.live_heap_block_size(&consumed).is_some());
        assert_eq!(check(1).retired_allocations.len(), 1);
        moves.push((size, work));

        // A call that may open the abstract owner ends the moved allocation
        // and finds, without expanding them, that the caller's own live on.
        // A store stands for the call's own effect, which ends the search
        // for that effect before the claims that made the setup.
        let bytes_of = || size_terms::int32_allocation_size(bytes.clone());
        let holding = memory
            .clone()
            .with_sealed_allocations(vec![(consumed.clone(), bytes_of())])
            .store(external_pointer(934_000), crate::kernel::uint8(7));
        let sealed = ExecutionState::new().with_memory(holding);
        let none = ResourceContext::new();
        let (opened, work) = crate::instrumentation::measure_deterministic_work(|| {
            apply_verified_heap_allocation_delta(
                &sealed,
                &none,
                &[],
                &kept,
                true,
                &none,
                interface,
                &assumptions,
                &sealed,
                &sealed,
            )
            .unwrap()
        });
        assert!(opened.memory.live_heap_block_size(&consumed).is_none());
        assert!(opened.memory.live_heap_block_size(&heap(933_001)).is_some());
        assert!(!opened.memory.has_sealed_allocations());
        openings.push((size, work));

        if size == 16 {
            let kept_with_continuation = kept.unchecked_with_fact(allocation(consumed.clone()));
            let continued =
                apply(&kept_with_continuation).expect("a kept token continues the input");
            assert!(continued.retired_allocations.is_empty());
            assert!(continued.memory.live_heap_block_size(&consumed).is_some());
        }
    }
    assert!(
        samples.windows(2).all(|pair| pair[1].1 <= 2 * pair[0].1),
        "retirement grows with unrelated folded allocations: {samples:?}"
    );
    assert!(
        moves.windows(2).all(|pair| pair[1].1 <= 2 * pair[0].1),
        "a move inspected the retained frame: {moves:?}"
    );
    assert!(
        openings.windows(2).all(|pair| pair[1].1 <= 2 * pair[0].1),
        "opening an owner expanded the retained frame: {openings:?}"
    );
}

#[test]
fn allocation_size_graph_queries_scale_without_fact_index() {
    for size in [16u64, 64, 256, 512] {
        let _session = crate::kernel::VerificationSession::enter();
        let var = |id| size_terms::int32_variable(id);
        let offset = |value| size_terms::int32_add(value, size_terms::int32_literal(1));
        let base = external_pointer(930_020);
        let input_size = offset(var(0));
        let mut context = PureFactContext::new();
        for index in 0..size {
            context = context.assume_condition_field(
                size_terms::conditions::int32_equal(var(index), var(index + 1)),
                true,
            );
        }
        let _scope = context.enter_id_scope();
        PureFactContext::reset_bitvector_equality_index_fact_visits();
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            for index in 1..=size {
                let output_size = offset(var(index));
                assert_eq!(
                    allocation_continuity(
                        &base,
                        &size_terms::int32_allocation_size(input_size.clone()),
                        &base,
                        &size_terms::int32_allocation_size(output_size),
                        &context,
                    ),
                    AllocationContinuity::Same,
                );
            }
        });
        assert_eq!(PureFactContext::bitvector_equality_index_fact_visits(), 0);
        assert!(work < 300 * size as usize, "size={size}, work={work}");
    }
}

/// [`allocation_size_graph_queries_scale_without_fact_index`] with 64-bit
/// sizes: continuity of two `uint64` byte counts made equal by a chain of
/// `size` facts is answered by the 64-bit equality graph, without visiting
/// the fact index, in work linear in the queries.
#[test]
fn uint64_allocation_size_graph_queries_scale_without_fact_index() {
    for size in [16u64, 64, 256, 512] {
        let _session = crate::kernel::VerificationSession::enter();
        let var = |id| size_terms::uint64_var(Variable(id));
        let allocation_size = |value| {
            AllocationSize::uint64(size_terms::stored_at(
                crate::kernel::MachineIntegerType::UInt64,
                size_terms::uint64_binary(
                    crate::kernel::MachineBinaryOp::Add,
                    value,
                    size_terms::uint64_literal(1),
                ),
            ))
        };
        let base = external_pointer(930_030);
        let input_size = allocation_size(var(0));
        let mut context = PureFactContext::new();
        for index in 0..size {
            context = context.assume_condition_field(
                size_terms::conditions::uint64_equal(var(index), var(index + 1)),
                true,
            );
        }
        let _scope = context.enter_id_scope();
        PureFactContext::reset_bitvector_equality_index_fact_visits();
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            for index in 1..=size {
                let output_size = allocation_size(var(index));
                assert_eq!(
                    allocation_continuity(&base, &input_size, &base, &output_size, &context,),
                    AllocationContinuity::Same,
                );
            }
        });
        assert_eq!(PureFactContext::bitvector_equality_index_fact_visits(), 0);
        assert!(work < 300 * size as usize, "size={size}, work={work}");
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 2.2s in the parallel gate"]
fn allocation_companion_alias_lookup_ignores_unrelated_storage_and_alias_stars() {
    for hit in [false, true] {
        let mut work = Vec::new();
        for size in [16u64, 64, 256, 1024] {
            let _session = VerificationSession::enter();
            let (base, caller, callee) = allocation_companion_call(size);
            let mut facts = PureFactContext::new();
            for id in 0..size {
                facts = facts.assume_condition_field(
                    StoredConditionTerm::address_equal(
                        &base.clone(),
                        &Address::symbolic(Variable(10_000_000 + id)),
                    ),
                    true,
                );
                facts = facts.assume_condition_field(
                    StoredConditionTerm::address_equal(
                        &Address::symbolic(Variable(20_000_000 + id)),
                        &Address::symbolic(Variable(30_000_000 + id)),
                    ),
                    true,
                );
            }
            let alias = Address::symbolic(Variable(if hit {
                10_000_000 + size - 1
            } else {
                40_000_000
            }));
            let output = ResourceFact::own_allocation(alias, 4);
            let (returned, measured) = crate::instrumentation::measure_deterministic_work(|| {
                transfer_population_call_facts(
                    callee.clone(),
                    &callee,
                    &caller,
                    &callee,
                    std::iter::once(&output),
                    &[],
                    &facts,
                )
                .unwrap()
            });
            let finished = returned
                .population_effects
                .creation
                .as_ref()
                .unwrap()
                .finish_call(caller.population_effects.creation.as_ref().unwrap());
            assert_eq!(finished.is_ok(), hit);
            work.push(measured);
        }
        assert!(
            work.iter().max().unwrap() <= &(work[0] + 80),
            "hit={hit}, alias and storage growth changed one return transfer: {work:?}"
        );
    }
}

#[test]
fn exit_allocation_candidates_ignore_unrelated_token_owners() {
    let function = program_function(
        ProgramType::Void,
        "allocation_candidates",
        vec![],
        program_return(program_void_value()),
    );
    let token = ResourceFact::own_allocation(external_pointer(930_900), 4);
    let assumptions = PureFactContext::new();
    let mut work_by_size = Vec::new();
    for count in [4, 16, 64] {
        let resources = ResourceContext::new().unchecked_with_facts(
            (0..count).map(|id| ResourceFact::own_token(format!("unrelated_{id}"), vec![])),
        );
        let with_token = resources.clone().unchecked_with_fact(token.clone());
        let (selected, work) = crate::instrumentation::measure_deterministic_work(|| {
            with_token
                .owned_allocation_tokens()
                .cloned()
                .collect::<Vec<_>>()
        });
        assert_eq!(selected, std::slice::from_ref(&token));
        let retired = with_token.without_exact_representation(&token).unwrap();
        let state = ExecutionState::new().with_resource_context(retired);
        let (result, absence_work) = crate::instrumentation::measure_deterministic_work(|| {
            project_exit_allocations(&state, &function, &assumptions).unwrap()
        });
        assert!(result.is_none());
        work_by_size.push((work, absence_work));
    }
    assert_eq!(work_by_size, [(1, 0); 3]);
}

/// Choosing the folded resources that may own an allocation visits only the
/// members of the families asked for.
#[test]
fn folded_owners_of_a_family_ignore_members_of_other_families() {
    let argument = |id: u64| {
        vec![crate::kernel::test_terms::int32_pointer(external_pointer(
            931_000 + id,
        ))]
    };
    let mut work_by_size = Vec::new();
    for count in [4, 16, 64] {
        let owner = ResourceFact::own_composite("owner".into(), argument(0));
        let resources = ResourceContext::new()
            .unchecked_with_facts(
                (1..=count).map(|id| ResourceFact::own_composite("plain".into(), argument(id))),
            )
            .unchecked_with_fact(owner.clone());
        let (selected, work) = crate::instrumentation::measure_deterministic_work(|| {
            resources
                .owned_folded_of_families(|name| name == "owner")
                .cloned()
                .collect::<Vec<_>>()
        });
        assert_eq!(selected, [owner]);
        let (absent, absence_work) = crate::instrumentation::measure_deterministic_work(|| {
            resources
                .owned_folded_of_families(|name| name == "missing")
                .count()
        });
        assert_eq!(absent, 0);
        work_by_size.push((work, absence_work));
    }
    assert_eq!(work_by_size, [(1, 0); 3]);
}

/// Freeing a block this function allocated does not visit the others held by
/// abstract owners. Freeing an unidentified one ends each of them once.
#[test]
fn a_free_visits_only_the_sealed_blocks_it_may_be() {
    let context = PureFactContext::new();
    let block = |index| {
        Address::new(
            AddressBase::Heap(980_000 + index),
            AddressOffset::constant(0),
        )
    };
    let size = || int32_allocation_size(int32_literal(4));
    let mut known = Vec::new();
    let mut unknown = Vec::new();
    for count in [4u64, 16, 64, 256] {
        let _session = VerificationSession::enter();
        let mut memory = SymbolicMemory::new();
        for index in 0..=count {
            memory = memory
                .with_heap_allocation_claim(block(index), size())
                .unwrap();
        }
        let sealed = memory
            .with_sealed_allocations((1..=count).map(|index| (block(index), size())).collect());
        let end = |memory: SymbolicMemory, freed: &Address| {
            crate::instrumentation::measure_deterministic_work(|| {
                memory.with_unmatched_sealed_allocations_ended(
                    freed,
                    &context,
                    &ResourceContext::new(),
                )
            })
        };
        let (kept, work) = end(sealed.clone(), &block(0));
        assert!(kept.live_heap_block_size(&block(1)).is_some());
        known.push(work);
        let stranger = Address::symbolic(Variable(931_500));
        let (ended, work) = end(sealed, &stranger);
        assert!(!ended.has_sealed_allocations());
        assert!((1..=count).all(|index| ended.live_heap_block_size(&block(index)).is_none()));
        assert!(ended.live_heap_block_size(&block(0)).is_some());
        unknown.push(work);
        let (_, again) = end(ended, &stranger);
        assert_eq!(again, 0);
    }
    assert!(known.iter().all(|work| *work == known[0]), "{known:?}");
    for pair in unknown.windows(2) {
        assert!(pair[1] <= pair[0] * 5, "{unknown:?}");
    }
}

/// A call takes the blocks at `x` and `y` and gives back a resource whose body
/// alone says that its block is `y`. Reading that body retires the block at
/// `x`, and its cost does not grow with the resources of the same family the
/// caller keeps, or with the facts it holds about other pointers.
#[test]
fn a_returned_bodys_fact_settles_which_block_is_freed_at_a_bounded_cost() {
    use crate::kernel::program_expression::{int32_literal, variable};

    let named = |facts| {
        program_function(
            ProgramType::Void,
            "unused",
            vec![],
            program_return(program_void_value()),
        )
        .with_composite_resource_definitions(vec![CompositeResourceDefinition::new(
            "named_block",
            vec![
                program_parameter("p", ProgramType::Int32.ptr()),
                program_parameter("q", ProgramType::Int32.ptr()),
            ],
            None,
            false,
            vec![
                ResourceSpec::owned_memory(MemorySegment::new(
                    variable("p"),
                    int32_literal(0),
                    int32_literal(1),
                )),
                ResourceSpec::token(
                    ResourceAccessMode::Own,
                    ResourceFact::ALLOCATION_RESOURCE_NAME.into(),
                    vec![variable("p"), int32_literal(4)],
                    vec![ProgramType::Int32.ptr(), ProgramType::Int32],
                ),
            ],
            facts,
        )])
    };
    let stating = named(vec![SpecProposition::Comparison {
        left: SpecExpression::ProgramExpression(variable("p")),
        operator: ComparisonOperator::Equal,
        right: SpecExpression::ProgramExpression(variable("q")),
    }]);
    let silent = named(vec![]);
    // The allocations are distinct heap blocks; the other pointers may be any.
    let (x, y, result) = (0, 1, 1_001);
    let block = |id: u64| {
        if id < 1_000 {
            Address::new(AddressBase::Heap(935_000 + id), AddressOffset::constant(0))
        } else {
            Address::new(
                AddressBase::Symbolic(Variable(935_000 + id)),
                AddressOffset::constant(0),
            )
        }
    };
    let bytes = size_terms::int32_literal(4);
    let allocation =
        |id| ResourceFact::own_allocation(block(id), size_terms::stored(bytes.clone()));
    let named_block = |id, name| {
        ResourceFact::own_composite(
            "named_block".into(),
            vec![
                size_terms::int32_pointer(block(id)),
                size_terms::int32_pointer(block(name)),
            ],
        )
    };
    let input = ResourceContext::new()
        .unchecked_with_fact(allocation(x))
        .unchecked_with_fact(allocation(y));
    let output = ResourceContext::new().unchecked_with_fact(named_block(result, y));
    let mut samples = Vec::new();
    for size in [16, 64, 256] {
        let mut memory = SymbolicMemory::new();
        for id in [x, y] {
            memory = memory
                .with_heap_allocation_claim(
                    block(id),
                    size_terms::int32_allocation_size(bytes.clone()),
                )
                .expect("a fresh live object");
        }
        let mut kept = ResourceContext::new();
        let mut assumptions = PureFactContext::new();
        for id in (10..).take(size) {
            kept = kept.unchecked_with_fact(named_block(id, 2_000 + id));
            assumptions = assumptions.assume_proposition(Proposition::condition_is(
                StoredConditionTerm::address_equal(&block(id), &block(2_000 + id)),
                true,
            ));
        }
        let state = ExecutionState::new().with_memory(memory);
        let freed = |function: &ProgramFunction| {
            let (delta, work) = crate::instrumentation::measure_deterministic_work(|| {
                apply_verified_heap_allocation_delta(
                    &state,
                    &input,
                    &[],
                    &kept,
                    false,
                    &output,
                    function.contract_interface(),
                    &assumptions,
                    &state,
                    &state,
                )
            });
            let memory = delta.expect("the call's effect on its blocks").memory;
            let freed = memory.is_deallocated_heap_address(&block(x), &assumptions);
            (freed, work)
        };
        let (is_freed, unread) = freed(&silent);
        assert!(!is_freed, "nothing says which block came back");
        let (is_freed, work) = freed(&stating);
        assert!(is_freed, "the body says that the block at y came back");
        samples.push((size, unread, work));
    }
    assert!(
        samples
            .windows(2)
            .all(|pair| pair[1].2 - pair[1].1 <= 2 * (pair[0].2 - pair[0].1)),
        "reading the returned body grows with what the caller keeps: {samples:?}"
    );
}
