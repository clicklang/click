// Scaling tests of `src/kernel/tests/heap_tests.rs`: deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;
use crate::kernel::test_terms::{
    int32_literal, int32_subtract, int32_var, int32_variable, scale_int32, scaled_int32_root,
    stored,
};

#[test]
fn aliased_read_validity_lookup_ignores_unrelated_facts() {
    let memory = SymbolicMemory::new();
    let pointer = Address::new(AddressBase::Heap(941_000), AddressOffset::constant(0));
    let alias = Address::symbolic(Variable(941_001));
    let validity = Proposition::MemoryReadDefined {
        point: Default::default(),
        at: None,
        memory: memory.clone(),
        pointer: pointer.offset_by_bytes(4),
        value_type: ProgramType::Int32,
    };
    let field_alias = alias.offset_by_bytes(4);
    let mut samples = Vec::new();
    for count in [0, 16, 64, 256] {
        let mut unrelated = PureFactContext::new().assume_proposition(Proposition::condition_is(
            StoredConditionTerm::address_equal(&alias.clone(), &pointer.clone()),
            true,
        ));
        for index in 1..=count {
            unrelated = unrelated.assume_proposition(Proposition::MemoryReadDefined {
                point: Default::default(),
                at: None,
                memory: memory.clone(),
                pointer: Address::new(
                    AddressBase::Heap(942_000 + index),
                    AddressOffset::constant(0),
                ),
                value_type: ProgramType::Int32,
            });
        }
        let assumptions = unrelated.clone().assume_proposition(validity.clone());
        let (proved, work) = crate::instrumentation::measure_deterministic_work(|| {
            assumptions.has_memory_read_defined_evidence(
                &memory,
                &Default::default(),
                &field_alias,
                ProgramType::Int32,
            )
        });
        assert!(proved);
        samples.push(work);
        assert!(!unrelated.has_memory_read_defined_evidence(
            &memory,
            &Default::default(),
            &field_alias,
            ProgramType::Int32
        ));
    }
    assert!(
        samples.windows(2).all(|pair| pair[1] <= pair[0] + 16),
        "{samples:?}"
    );
}

#[test]
fn read_validity_lookup_ignores_unrelated_cells() {
    let memory = SymbolicMemory::new();
    let pointer = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0));
    let validity = Proposition::MemoryReadDefined {
        point: Default::default(),
        at: None,
        memory: memory.clone(),
        pointer: pointer.clone(),
        value_type: ProgramType::Int32,
    };
    let mut samples = Vec::new();
    for count in [0, 16, 64, 256] {
        let mut unrelated = PureFactContext::new();
        for index in 1..=count {
            unrelated = unrelated.assume_proposition(Proposition::MemoryReadDefined {
                point: Default::default(),
                at: None,
                memory: memory.clone(),
                pointer: Address::new(
                    AddressBase::ExternalArgument,
                    AddressOffset::constant(index * 4),
                ),
                value_type: ProgramType::Int32,
            });
        }
        let assumptions = unrelated.clone().assume_proposition(validity.clone());
        let (proved, work) = crate::instrumentation::measure_deterministic_work(|| {
            assumptions.has_memory_read_defined_evidence(
                &memory,
                &Default::default(),
                &pointer,
                ProgramType::Int32,
            )
        });
        assert!(proved);
        samples.push(work);
        assert!(!unrelated.has_memory_read_defined_evidence(
            &memory,
            &Default::default(),
            &pointer,
            ProgramType::Int32
        ));
    }
    assert!(
        samples.windows(2).all(|pair| pair[1] <= pair[0] + 16),
        "{samples:?}"
    );
}

#[test]
fn unknown_read_validity_does_not_resolve_unrelated_cells() {
    let target = Address::new(
        AddressBase::ExternalArgument,
        scaled_int32_root(int32_var(Variable(770)), 4),
    );
    let mut samples = Vec::new();
    for count in [0, 16, 64, 256] {
        let mut memory = SymbolicMemory::new();
        for index in 0..count {
            memory = memory.store(
                Address::new(
                    AddressBase::ExternalArgument,
                    AddressOffset::constant(index * 4),
                ),
                int32(index as u32),
            );
        }
        let (proved, work) = crate::instrumentation::measure_deterministic_work(|| {
            PureFactContext::new().proves_memory_read_defined(
                &memory,
                &Default::default(),
                &target,
                ProgramType::Int32,
            )
        });
        assert!(!proved);
        samples.push(work);
    }
    assert!(
        samples.windows(2).all(|pair| pair[1] <= pair[0] + 16),
        "{samples:?}"
    );
}

#[test]
fn defined_read_survives_failed_allocation_after_an_unrelated_store() {
    let address = Address::new(AddressBase::Heap(9100), AddressOffset::constant(0));
    let mut samples = Vec::new();
    for count in [8, 16, 32, 64] {
        let mut memory = SymbolicMemory::new().with_block(address.base.clone(), 4);
        let mut assumptions = PureFactContext::new();
        for index in 0..count {
            assumptions = assumptions.assume_proposition(Proposition::MemoryReadDefined {
                point: Default::default(),
                at: None,
                memory: memory.clone(),
                pointer: address.clone(),
                value_type: ProgramType::Int32,
            });
            memory = memory.store(
                Address::new(AddressBase::Heap(9200 + index), AddressOffset::constant(0)),
                int32(1),
            );
        }
        let request = Address::new(
            AddressBase::Symbolic(Variable(9300)),
            AddressOffset::constant(0),
        );
        let pending =
            memory.with_pending_heap_allocation(request.clone(), AllocationSize::int32(4), false);
        // C assigns malloc's result before branching on it. That intervening
        // store prevents failure from merely interning back to the old memory.
        let pending = pending.store(
            Address::new("local:result".into(), AddressOffset::constant(0)),
            ProgramValue::pointer(request.clone()),
        );
        // Supply validity at the selected adjacent transition's entry.
        // Earlier history is deliberately not an implicit proof argument.
        let assumptions = assumptions.assume_proposition(Proposition::MemoryReadDefined {
            point: Default::default(),
            at: None,
            memory: pending.clone(),
            pointer: address.clone(),
            value_type: ProgramType::Int32,
        });
        let (failed, _, _) = pending
            .resolve_pending_heap_allocation(&request, false)
            .unwrap();
        let goal = Proposition::MemoryReadDefined {
            point: Default::default(),
            at: None,
            memory: failed.clone(),
            pointer: address.clone(),
            value_type: ProgramType::Int32,
        };
        let (proved, work) = crate::instrumentation::measure_deterministic_work(|| {
            crate::kernel::PureFactContext::settles_exactly(&assumptions, &goal)
        });
        assert!(proved, "failure to allocate must preserve an existing read");
        samples.push(work);
        let changed = failed.with_call_memory_havoc(
            Variable(9301),
            &[crate::kernel::test_terms::int32_literal_range(
                address.clone(),
                0,
                1,
            )],
            &assumptions,
            None,
        );
        assert!(!assumptions.has_memory_read_defined_evidence(
            &changed,
            &Default::default(),
            &address,
            ProgramType::Int32
        ));
    }
    assert!(
        samples.windows(2).all(|pair| pair[1] <= pair[0] + 16),
        "{samples:?}"
    );
}

#[test]
fn free_allocation_discovery_ignores_unrelated_resource_tokens() {
    let _session = crate::kernel::VerificationSession::enter();
    let base = Address::symbolic(Variable(948_000));
    let mut samples = Vec::new();
    for count in [0, 16, 64, 256] {
        let mut resources = ResourceContext::new()
            .unchecked_with_fact(ResourceFact::own_allocation(base.clone(), 16))
            .unchecked_with_fact(ResourceFact::own_memory(
                crate::kernel::test_terms::int32_literal_range(base.clone(), 0, 4),
            ));
        for index in 0..count {
            resources = resources.unchecked_with_fact(ResourceFact::own_allocation(
                Address::new(
                    AddressBase::Heap(948_100 + index),
                    AddressOffset::constant(0),
                ),
                16,
            ));
        }
        let state = ExecutionState::new()
            .with_resource_context(resources)
            .with_local("p", ProgramValue::pointer(base.clone()));
        let (paths, work) = crate::instrumentation::measure_deterministic_work(|| {
            execute_execution_statement_paths(
                &state,
                &program_heap_free(crate::kernel::program_expression::variable("p")),
                &PureFactContext::new(),
                ExecutionContext::verify_loops(&ExecutionEnvironment::new()),
                &mut ExecutionBudget::default(),
            )
            .expect("selected declared allocation should free")
        });
        let [
            StatementExecutionPath {
                outcome: StatementOutcome::Normal(after),
                ..
            },
        ] = paths.as_slice()
        else {
            panic!("expected one successful free: {paths:?}");
        };
        assert!(
            after
                .memory()
                .is_deallocated_heap_address(&base, &PureFactContext::new())
        );
        assert_eq!(after.resources().facts().len(), count as usize);
        samples.push(work);
    }
    assert!(
        samples.windows(2).all(|pair| pair[1] <= pair[0] + 32),
        "{samples:?}"
    );
}

#[test]
fn heap_free_borrow_obligation_ignores_unrelated_aliases_and_borrows() {
    let _session = VerificationSession::enter();
    let state = successful_heap_allocation_state();
    let free = program_heap_free(crate::kernel::program_expression::variable("p"));
    let backing_base = Address::symbolic(Variable(949_000));
    for grow_aliases in [true, false] {
        let mut samples = Vec::new();
        for count in [4, 16, 64] {
            let mut ledger = BorrowLedger::new();
            let owner = ledger.fresh_participant().unwrap();
            let reader = ledger.fresh_participant().unwrap();
            let mut assumptions = PureFactContext::new();
            if grow_aliases {
                for i in 0..count {
                    assumptions = assumptions.assume_condition_field(
                        StoredConditionTerm::address_equal(
                            &backing_base.clone(),
                            &Address::symbolic(Variable(950_000 + i)),
                        ),
                        true,
                    );
                }
            }
            for i in 0..if grow_aliases { 1 } else { count } {
                let backing =
                    ResourceFact::own_memory(crate::kernel::test_terms::int32_literal_range(
                        Address::symbolic(Variable(949_000 + i)),
                        0,
                        1,
                    ));
                let occurrence = ResourceContext::new()
                    .unchecked_with_fact(backing.clone())
                    .unique_owned_occurrence_for_fact(&backing)
                    .unwrap()
                    .0;
                let opening = ledger.lend(owner, reader, occurrence, backing).unwrap();
                ledger = ledger.apply(&opening.transition).unwrap();
            }
            let state = state.clone().with_borrow_ledger(Some(ledger));
            let (paths, work) = crate::instrumentation::measure_deterministic_work(|| {
                execute_execution_statement_paths(
                    &state,
                    &free,
                    &assumptions,
                    ExecutionContext::verify_loops(&ExecutionEnvironment::new()),
                    &mut ExecutionBudget::default(),
                )
                .unwrap()
            });
            let [
                StatementExecutionPath {
                    outcome: StatementOutcome::Normal(_),
                    obligations,
                    ..
                },
            ] = paths.as_slice()
            else {
                panic!("expected one conditional free path: {paths:?}");
            };
            let [obligation] = obligations.as_slice() else {
                panic!("expected one borrow obligation");
            };
            assert!(matches!(
                obligation.proposition(),
                Proposition::ResourceSeparate { .. }
            ));
            samples.push(work);
        }
        assert!(
            samples.iter().all(|work| *work <= samples[0] + 32),
            "{grow_aliases}: {samples:?}"
        );
    }
}

#[test]
fn realloc_borrow_requirement_work_is_bounded_by_the_pending_result() {
    let _session = VerificationSession::enter();
    let state =
        successful_heap_allocation_state().with_local("q", ProgramValue::pointer(Address::null()));
    let borrow_base = Address::symbolic(Variable(954_000));
    for grow_aliases in [true, false] {
        let mut samples = Vec::new();
        for count in [4, 16, 64] {
            let mut assumptions = PureFactContext::new();
            if grow_aliases {
                for i in 0..count {
                    assumptions = assumptions.assume_condition_field(
                        StoredConditionTerm::address_equal(
                            &borrow_base.clone(),
                            &Address::symbolic(Variable(955_000 + i)),
                        ),
                        true,
                    );
                }
            }
            let mut ledger = BorrowLedger::new();
            let lender = ledger.fresh_participant().unwrap();
            let borrower = ledger.fresh_participant().unwrap();
            for i in 0..if grow_aliases { 1 } else { count } {
                let backing =
                    ResourceFact::own_memory(crate::kernel::test_terms::int32_literal_range(
                        Address::symbolic(Variable(954_000 + i)),
                        0,
                        1,
                    ));
                let occurrence = ResourceContext::new()
                    .unchecked_with_fact(backing.clone())
                    .unique_owned_occurrence_for_fact(&backing)
                    .unwrap()
                    .0;
                let opening = ledger.lend(lender, borrower, occurrence, backing).unwrap();
                ledger = ledger.apply(&opening.transition).unwrap();
            }
            let state = state.clone().with_borrow_ledger(Some(ledger));
            let (paths, work) = crate::instrumentation::measure_deterministic_work(|| {
                let pending = start_test_realloc(&state, &assumptions);
                resolve_test_realloc(&pending)
            });
            assert_eq!(paths.len(), 2);
            assert!(
                paths
                    .iter()
                    .all(|path| matches!(path.outcome, StatementOutcome::Normal(_)))
            );
            assert_eq!(
                paths
                    .iter()
                    .map(|path| path.obligations.len())
                    .sum::<usize>(),
                1
            );
            samples.push(work);
        }
        assert!(
            samples.iter().all(|work| *work <= samples[0] + 32),
            "{grow_aliases}: {samples:?}"
        );
    }
}

#[test]
fn realloc_reference_check_ignores_unrelated_resource_tokens() {
    let _session = crate::kernel::VerificationSession::enter();
    let mut samples = Vec::new();
    for count in [0, 16, 64, 256] {
        let state = successful_heap_allocation_state();
        let mut resources = state.resources().clone();
        for index in 0..count {
            resources = resources.unchecked_with_fact(ResourceFact::own_allocation(
                Address::new(
                    AddressBase::Heap(949_100 + index),
                    AddressOffset::constant(0),
                ),
                16,
            ));
        }
        let state = state
            .with_resource_context(resources)
            .with_local("q", ProgramValue::pointer(Address::null()));
        let (paths, work) = crate::instrumentation::measure_deterministic_work(|| {
            execute_execution_statement_paths(
                &state,
                &program_reallocate_then_assign(
                    0,
                    "q",
                    ProgramType::Int32.ptr(),
                    vec![
                        crate::kernel::program_expression::variable("p"),
                        crate::kernel::program_expression::int32_literal(8),
                    ],
                ),
                &PureFactContext::new(),
                ExecutionContext::verify_loops(&ExecutionEnvironment::new()),
                &mut ExecutionBudget::default(),
            )
            .expect("reallocation should produce a pending result")
        });
        assert!(
            matches!(
                paths.as_slice(),
                [StatementExecutionPath {
                    outcome: StatementOutcome::Normal(_),
                    ..
                }]
            ),
            "{paths:?}"
        );
        samples.push(work);
    }
    assert!(
        samples.windows(2).all(|pair| pair[1] <= pair[0] + 32),
        "{samples:?}"
    );
}

#[test]
fn reallocating_block_lookup_ignores_unrelated_pending_reallocations() {
    let _session = VerificationSession::enter();
    let old = |index| Address::new(AddressBase::Heap(index), AddressOffset::constant(0));
    let mut samples = Vec::new();
    for count in [1, 16, 256] {
        let mut memory = SymbolicMemory::new();
        let mut facts = PureFactContext::new();
        let equal = |index: u64| Address::symbolic(Variable(980_000 + index));
        for index in 0..count {
            facts = facts.assume_proposition(Proposition::condition_is(
                StoredConditionTerm::address_equal(&equal(index), &old(960_000 + index)),
                true,
            ));
            memory = memory.with_pending_heap_reallocation(
                Address::symbolic(Variable(970_000 + index)),
                PendingReallocation {
                    old_pointer: old(960_000 + index),
                    old_bytes: AllocationSize::int32(8),
                    zeroed_prefix: None,
                    copied_cells: Vec::new(),
                    initialized_prefix: Vec::new(),
                    retirement_separation: None,
                },
            );
        }
        memory.retain_freed_allocations(&facts);
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(memory.is_in_reallocating_block(&old(960_000)));
            // The name the old block's result had before its null check.
            assert!(memory.is_in_reallocating_block(&Address::symbolic(Variable(960_000))));
            assert!(!memory.is_in_reallocating_block(&old(969_999)));
            // The result of a call that returned the old block.
            assert_eq!(
                memory.reallocating_block_equal_to(&equal(0), &facts, |_| false),
                Some(old(960_000))
            );
            assert_eq!(
                memory.reallocating_block_equal_to(&equal(5_000), &facts, |_| false),
                None
            );
        });
        samples.push(work);
    }
    assert!(
        samples.windows(2).all(|pair| pair[1] <= pair[0] + 16),
        "{samples:?}"
    );
}

/// One class of pointers can hold a freed block and, further on, one whose
/// `realloc` is undecided. A pointer to the freed one is still found.
#[test]
fn a_block_being_reallocated_does_not_hide_a_freed_one_in_its_class() {
    let _session = VerificationSession::enter();
    // Blocks that calls returned.
    let block = |index| Address::symbolic(Variable(index));
    let (freed, old) = (block(959_000), block(960_000));
    let alias = Address::symbolic(Variable(986_000));
    let equal = |left: &Address, right: &Address| {
        Proposition::condition_is(StoredConditionTerm::address_equal(left, right), true)
    };
    let facts = PureFactContext::new()
        .assume_proposition(equal(&alias, &freed.offset_by_bytes(4)))
        .assume_proposition(equal(&freed, &old.offset_by_bytes(32)));
    let memory = SymbolicMemory::new()
        .with_heap_allocation_claim(freed.clone(), AllocationSize::int32(int32_literal(8)))
        .expect("a fresh claim")
        .free_heap_block(&freed, &facts)
        .expect("a live block");
    memory.retain_freed_allocations(&facts);
    let memory = memory.with_pending_heap_reallocation(
        Address::symbolic(Variable(970_000)),
        PendingReallocation {
            old_pointer: old,
            old_bytes: AllocationSize::int32(8),
            zeroed_prefix: None,
            copied_cells: Vec::new(),
            initialized_prefix: Vec::new(),
            retirement_separation: None,
        },
    );
    assert_eq!(
        memory.deallocated_heap_allocation_equal_to(&alias, &facts, |_| false),
        Some(freed)
    );
}

#[test]
fn typed_pending_heap_binding_uses_the_allocation_delta() {
    let class = crate::kernel::effective_type::CAccessClass::Struct(
        crate::kernel::effective_type::CStructClass::opaque("node"),
    );
    let mut samples = Vec::new();
    for count in [16, 64, 256, 1024] {
        let mut memory = SymbolicMemory::new();
        for index in 0..count {
            memory = memory.with_pending_typed_heap_allocation(
                Address::symbolic(Variable(950_000 + index)),
                AllocationSize::int32(8),
                false,
                Some(class.clone()),
            );
        }
        let ((next, resolved), work) = crate::instrumentation::measure_deterministic_work(|| {
            let base = Address::symbolic(Variable(960_000));
            let next = memory.clone().with_pending_typed_heap_allocation(
                base.clone(),
                AllocationSize::int32(8),
                false,
                Some(class.clone()),
            );
            let (resolved, _, address) = next
                .clone()
                .resolve_pending_heap_allocation(&base, true)
                .unwrap();
            assert_eq!(resolved.declared_class(&address), Some(class.clone()));
            (next, resolved)
        });
        assert_eq!(next.heap.pending_object_classes.len(), count as usize + 1);
        assert_eq!(resolved.heap.pending_object_classes.len(), count as usize);
        assert!(work > 0);
        samples.push(work);
    }
    assert!(
        samples.windows(2).all(|pair| pair[1] <= pair[0] + 16),
        "{samples:?}"
    );
}

/// Deciding a pending allocation renames its pointer in the cells that hold it,
/// found by the block and not among the other cells or pending blocks.
#[test]
fn resolving_a_stored_pending_block_ignores_unrelated_cells() {
    let mut samples = Vec::new();
    for count in [16, 64, 256, 1024] {
        let block = Address::symbolic(Variable(970_000));
        let field = Address::symbolic(Variable(970_001));
        let mut memory = SymbolicMemory::new();
        for index in 0..count {
            memory = memory.store(
                Address::symbolic(Variable(971_000 + index)),
                ProgramValue::pointer(Address::symbolic(Variable(973_000 + index))),
            );
            memory = memory.with_pending_heap_allocation(
                Address::symbolic(Variable(975_000 + index)),
                AllocationSize::int32(4),
                false,
            );
        }
        let state = ExecutionState::new().with_memory(
            memory
                .with_pending_heap_allocation(block.clone(), AllocationSize::int32(4), false)
                .store(field.clone(), ProgramValue::pointer(block.clone())),
        );
        let ((cells, resolved), work) = crate::instrumentation::measure_deterministic_work(|| {
            let cells = state.memory().pending_allocation_cells(&block);
            let (memory, _, fresh) = state
                .memory()
                .clone()
                .resolve_pending_heap_allocation(&block, true)
                .unwrap();
            let resolved = memory.with_resolved_allocation_cells(&cells, &block, |held| {
                crate::kernel::eval::rebase_resolved_allocation(held, &block, &fresh)
            });
            (cells, resolved)
        });
        assert_eq!(cells.iter().collect::<Vec<_>>(), [&field]);
        let Some(ProgramValue::Pointer(held)) = resolved.known_value(&field) else {
            panic!("the field holds the fresh block");
        };
        assert!(matches!(held.address().base, AddressBase::Heap(970_000)));
        samples.push(work);
    }
    assert!(
        samples.windows(2).all(|pair| pair[1] <= pair[0] + 16),
        "{samples:?}"
    );
}

#[test]
fn free_ownership_lookup_ignores_unrelated_resources() {
    let base = Address::symbolic(Variable(946_000));
    let cell = Address::symbolic(Variable(946_001));
    let range = |p: Address| {
        ResourceFact::own_memory(crate::kernel::test_terms::int32_literal_range(p, 0, 1))
    };
    let assumptions = PureFactContext::new();
    let mut samples = Vec::new();
    for count in [0, 16, 64, 256] {
        let memory = SymbolicMemory::new()
            .with_heap_allocation_claim(base.clone(), AllocationSize::int32(4))
            .unwrap()
            .store(cell.clone(), int32(7));
        let mut ownership = ResourceContext::new().unchecked_with_fact(range(cell.clone()));
        for index in 0..count {
            ownership =
                ownership.unchecked_with_fact(range(Address::symbolic(Variable(947_000 + index))));
        }
        let (freed, work) = crate::instrumentation::measure_deterministic_work(|| {
            memory
                .free_heap_block_with_owned_frame(&base, &assumptions, &ownership)
                .unwrap()
        });
        assert_eq!(freed.load(&cell), ExpressionOutcome::Value(int32(7)));
        samples.push(work);
    }
    assert!(
        samples.windows(2).all(|pair| pair[1] <= pair[0] + 32),
        "{samples:?}"
    );
}

#[test]
fn sequential_frees_preserving_one_owned_cell_stay_near_linear() {
    let mut samples = Vec::new();
    for count in [8, 16, 32, 64] {
        let _session = crate::kernel::VerificationSession::enter();
        let cell = Address::symbolic(Variable(948_000));
        let range = |p: Address| {
            ResourceFact::own_memory(crate::kernel::test_terms::int32_literal_range(p, 0, 1))
        };
        let mut memory = SymbolicMemory::new().store(cell.clone(), int32(7));
        let mut ownership = ResourceContext::new().unchecked_with_fact(range(cell.clone()));
        let bases = (0..count)
            .map(|index| {
                Address::new(
                    AddressBase::Heap(949_000 + index),
                    AddressOffset::constant(0),
                )
            })
            .collect::<Vec<_>>();
        for base in &bases {
            memory = memory
                .with_heap_allocation_claim(base.clone(), AllocationSize::int32(4))
                .unwrap();
            ownership = ownership.unchecked_with_fact(range(base.clone()));
        }
        let assumptions = PureFactContext::new();
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            for base in bases {
                ownership = ownership
                    .clone()
                    .without_exact_representation(&range(base.clone()))
                    .unwrap();
                memory = memory
                    .clone()
                    .free_heap_block_with_owned_frame(&base, &assumptions, &ownership)
                    .unwrap();
                assert_eq!(memory.load(&cell), ExpressionOutcome::Value(int32(7)));
            }
        });
        samples.push(work);
    }
    assert!(
        samples.windows(2).all(|pair| pair[1] <= 3 * pair[0]),
        "{samples:?}"
    );
}

#[test]
fn sequential_free_pointer_frames_stay_near_linear() {
    let mut samples = Vec::new();
    for count in [8, 16, 32, 64] {
        let _session = crate::kernel::VerificationSession::enter();
        let cell = Address::symbolic(Variable(951_000));
        let value = Address::symbolic(Variable(951_001));
        let mut memory = SymbolicMemory::new().store(cell.clone(), ProgramValue::pointer(value));
        let mut resources = ResourceContext::new().unchecked_with_fact(ResourceFact::own_memory(
            crate::kernel::test_terms::int32_width_range(cell.clone(), 0, 1, 8),
        ));
        let bases = (0..count)
            .map(|index| {
                Address::new(
                    AddressBase::Heap(952_000 + index),
                    AddressOffset::constant(0),
                )
            })
            .collect::<Vec<_>>();
        for base in &bases {
            memory = memory
                .with_heap_allocation_claim(base.clone(), AllocationSize::int32(4))
                .unwrap();
            resources = resources
                .unchecked_with_fact(ResourceFact::own_allocation(base.clone(), 4))
                .unchecked_with_fact(ResourceFact::own_memory(
                    crate::kernel::test_terms::int32_literal_range(base.clone(), 0, 1),
                ));
        }
        let mut state = ExecutionState::new()
            .with_memory(memory)
            .with_resource_context(resources);
        let mut assumptions = PureFactContext::new();
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            for base in bases {
                state = state.clone().with_local("p", ProgramValue::pointer(base));
                let paths = execute_execution_statement_paths(
                    &state,
                    &program_heap_free(crate::kernel::program_expression::variable("p")),
                    &assumptions,
                    ExecutionContext::verify_loops(&ExecutionEnvironment::new()),
                    &mut ExecutionBudget::default(),
                )
                .unwrap();
                let [path] = paths.as_slice() else {
                    panic!("one free outcome")
                };
                let StatementOutcome::Normal(after) = &path.outcome else {
                    panic!("free succeeds: {:?}", path.outcome);
                };
                for fact in &path.facts {
                    assumptions = assumptions
                        .clone()
                        .assume_proposition(fact.proposition().clone());
                }
                state = after.as_ref().clone();
            }
        });
        samples.push(work);
    }
    assert!(
        samples.windows(2).all(|pair| pair[1] <= 3 * pair[0]),
        "{samples:?}"
    );
}

/// Frees one block while a pointer cell is viewed beside `count` others.
#[test]
fn a_free_finds_the_view_of_a_cached_cell_without_reading_the_others() {
    let mut samples = Vec::new();
    for count in [4, 64, 1024] {
        let _session = crate::kernel::VerificationSession::enter();
        let cell = Address::symbolic(Variable(955_000));
        let view = |base: Address| {
            ResourceFact::view_memory(crate::kernel::test_terms::int32_width_range(base, 0, 1, 8))
        };
        let freed = Address::new(AddressBase::Heap(956_000), AddressOffset::constant(0));
        let memory = SymbolicMemory::new()
            .store(
                cell.clone(),
                ProgramValue::pointer(Address::symbolic(Variable(955_001))),
            )
            .with_heap_allocation_claim(freed.clone(), AllocationSize::int32(4))
            .unwrap();
        let facts = PureFactContext::new();
        let kept = (0..count).fold(
            ResourceContext::new().unchecked_with_fact(view(cell.clone())),
            |kept, index| {
                kept.unchecked_with_fact(view(Address::symbolic(Variable(957_000 + index))))
            },
        );
        let free = || {
            memory
                .clone()
                .free_heap_block_with_owned_frame(&freed, &facts, &kept)
                .expect("a live block")
        };
        // The first read builds the context's access index.
        free();
        let (after, work) = crate::instrumentation::measure_deterministic_work(free);
        assert!(after.cells.get(&cell).is_some());
        samples.push(work);
    }
    assert!(
        samples.windows(2).all(|pair| pair[1] <= pair[0] + 24),
        "{samples:?}"
    );
}

#[test]
fn typed_validity_uses_one_storage_anchor_among_many_aliases() {
    let mut samples = Vec::new();
    for count in [1, 16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let base = Address::new("global:validity-anchor".into(), AddressOffset::constant(0));
        let query = Address::symbolic(Variable(960_000));
        let mut memory = SymbolicMemory::new()
            .with_block(base.base.clone(), 8)
            .store(base.offset_by_bytes(4), int32(7));
        let mut facts = PureFactContext::new();
        for index in 0..count {
            let alias = Address::symbolic(Variable(960_000 + index));
            facts = facts.assume_proposition(Proposition::condition_is(
                StoredConditionTerm::address_equal(&alias, &base.clone()),
                true,
            ));
            memory = memory.store(
                Address::new(
                    AddressBase::Heap(970_000 + index),
                    AddressOffset::constant(0),
                ),
                int32(9),
            );
        }
        // The equality supplies storage identity, not access authority.
        facts = facts.assume_proposition(Proposition::MemoryLoadable {
            point: Default::default(),
            memory: memory.clone(),
            base: query.clone(),
            bytes: stored(int32_literal(8)),
            wide: false,
        });
        let (proved, work) = crate::instrumentation::measure_deterministic_work(|| {
            facts.proves_memory_read_defined(
                &memory,
                &Default::default(),
                &query.offset_by_bytes(4),
                ProgramType::Int32,
            )
        });
        assert!(proved);
        samples.push(work);
        assert!(!facts.proves_memory_read_defined(
            &memory,
            &Default::default(),
            &query.offset_by_bytes(8),
            ProgramType::Int32,
        ));
    }
    assert!(
        samples.windows(2).all(|pair| pair[1] <= pair[0] + 24),
        "{samples:?}"
    );
}

/// Asks whether a pointer equal to a freed block is freed, beside `count`
/// other pointers of the same class, unrelated equalities and freed blocks. The
/// block is also asked for by the name its result had before the null check, and
/// by a pointer equal to that name.
#[test]
fn a_freed_pointer_query_through_an_equality_ignores_its_class_and_other_frees() {
    let heap = |id| Address::new(AddressBase::Heap(id), AddressOffset::constant(0));
    let equal = |left: &Address, right: &Address| {
        Proposition::condition_is(StoredConditionTerm::address_equal(left, right), true)
    };
    let mut first = Vec::new();
    let mut repeated = Vec::new();
    for count in [16, 64, 256] {
        let mut facts = PureFactContext::new();
        let mut memory = SymbolicMemory::new();
        let freed = heap(980_000);
        for index in 0..count {
            let alias = Address::symbolic(Variable(981_000 + index));
            facts = facts.assume_proposition(equal(&alias, &freed));
            let other = heap(982_000 + index);
            let result = Address::symbolic(Variable(983_000 + index));
            facts = facts.assume_proposition(equal(&result, &other));
            memory = memory
                .with_heap_allocation_claim(other.clone(), AllocationSize::int32(int32_literal(4)))
                .expect("a fresh claim")
                .free_heap_block(&other, &facts)
                .expect("a live block");
        }
        let query = Address::symbolic(Variable(981_000));
        let unchecked = Address::symbolic(Variable(980_000));
        let copied = Address::symbolic(Variable(985_000));
        facts = facts.assume_proposition(equal(&copied, &unchecked));
        let live = heap(984_000);
        // File the other frees; the measured delta is the last one.
        assert_eq!(
            memory.deallocated_heap_allocation_equal_to(&query, &facts, |_| false),
            None
        );
        let memory = memory
            .with_heap_allocation_claim(freed.clone(), AllocationSize::int32(int32_literal(4)))
            .expect("a fresh claim")
            .free_heap_block(&freed, &facts)
            .expect("a live block");
        for samples in [&mut first, &mut repeated] {
            let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
                for pointer in [&query, &unchecked, &copied] {
                    assert_eq!(
                        memory.deallocated_heap_allocation_equal_to(pointer, &facts, |_| false),
                        Some(freed.clone())
                    );
                }
                assert_eq!(
                    memory.deallocated_heap_allocation_equal_to(&live, &facts, |_| false),
                    None
                );
            });
            samples.push(work);
        }
    }
    for samples in [&first, &repeated] {
        assert!(
            samples.windows(2).all(|pair| pair[1] <= pair[0] + 24),
            "first {first:?}, repeated {repeated:?}"
        );
    }
}

/// Asks whether the argument that a freed block is named from lies in it, for a
/// constant and an index distance, as the argument's class, the other frees and
/// the unrelated bounds grow.
#[test]
fn a_freed_block_named_from_an_argument_is_found_beside_any_class_and_frees() {
    let argument = |offset| Address::new(AddressBase::ExternalArgument, offset);
    let named = AddressOffset::variable(Variable(987_000));
    let back = scale_int32(int32_subtract(int32_literal(0), int32_variable(987_001)), 4);
    let mut samples = Vec::new();
    for count in [16, 64, 256] {
        let bounded = |facts: PureFactContext, id| {
            use crate::kernel::test_terms::root_condition::signed_less_equal;
            [
                signed_less_equal(int32_literal(0), int32_variable(id)),
                signed_less_equal(int32_variable(id), int32_literal(3)),
            ]
            .into_iter()
            .fold(facts, |facts, bound| {
                facts.assume_proposition(Proposition::condition_is(bound, true))
            })
        };
        for start in [AddressOffset::constant(-4), back.clone()] {
            let mut facts = bounded(PureFactContext::new(), 987_001);
            let mut memory = SymbolicMemory::new();
            let query = argument(named.clone());
            for other in 0..count {
                let alias = Address::symbolic(Variable(988_000 + other));
                facts =
                    bounded(facts, 990_000 + other).assume_proposition(Proposition::condition_is(
                        StoredConditionTerm::address_equal(&alias, &query),
                        true,
                    ));
                let block = Address::new(
                    AddressBase::Heap(989_000 + other),
                    AddressOffset::constant(0),
                );
                memory = memory
                    .with_heap_allocation_claim(
                        block.clone(),
                        AllocationSize::int32(int32_literal(4)),
                    )
                    .expect("a fresh claim")
                    .free_heap_block(&block, &facts)
                    .expect("a live block");
            }
            memory.retain_freed_allocations(&facts);
            let freed = argument(AddressOffset::add(named.clone(), start));
            let memory = memory
                .with_heap_allocation_claim(freed.clone(), AllocationSize::int32(int32_literal(16)))
                .expect("a fresh claim")
                .free_heap_block(&freed, &facts)
                .expect("a live block");
            let alias = Address::symbolic(Variable(988_000));
            let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
                assert_eq!(
                    memory.deallocated_heap_allocation_holding(&query, &facts),
                    Some(freed.clone())
                );
                assert_eq!(
                    memory.deallocated_heap_allocation_equal_to(&alias, &facts, |_| false),
                    Some(freed.clone())
                );
                assert_eq!(
                    memory.deallocated_heap_allocation_equal_to(
                        &alias.offset_by_bytes(28),
                        &facts,
                        |_| false
                    ),
                    None
                );
            });
            samples.push(work);
        }
    }
    assert!(
        samples.windows(3).all(|window| window[2] <= window[0] + 24),
        "{samples:?}"
    );
}

/// Finds the freed block a pointer lies in, records one more equality and
/// frees one more block, as the other pointers and other freed blocks that
/// equalities put at a distance from the two grow. The equality that ties them
/// comes last. Admitting the equalities must stay near linear in their number.
#[test]
fn a_freed_block_is_found_beside_any_number_of_displaced_pointers() {
    let place = |id: u64| {
        Address::new(
            AddressBase::ExternalArgument,
            AddressOffset::variable(Variable(991_000 + id)),
        )
    };
    let equal = |left: Address, right: Address| {
        Proposition::condition_is(StoredConditionTerm::address_equal(&left, &right), true)
    };
    let release = |memory: SymbolicMemory, base: &Address, facts: &PureFactContext| {
        memory
            .with_heap_allocation_claim(base.clone(), AllocationSize::int32(int32_literal(8)))
            .expect("a fresh claim")
            .free_heap_block(base, facts)
            .expect("a live block")
    };
    let (mut samples, mut admissions, mut forks) = (Vec::new(), Vec::new(), Vec::new());
    for count in [16u64, 64, 256] {
        let (freed, used) = (place(0), place(1));
        let (facts, admission) = crate::instrumentation::measure_deterministic_work(|| {
            let mut facts = PureFactContext::new();
            for index in 0..count {
                let far = 100 * (index as u32 + 1);
                let (near, other) = (place(2 + index), place(1_002 + index));
                facts = facts
                    .assume_proposition(equal(near, freed.offset_by_bytes(far)))
                    .assume_proposition(equal(used.clone(), other.offset_by_bytes(far)));
            }
            facts.assume_proposition(equal(used.clone(), freed.offset_by_bytes(4)))
        });
        admissions.push(admission / count as usize);
        let mut memory = SymbolicMemory::new();
        for index in 0..count {
            memory = release(memory, &place(1_002 + index), &facts);
        }
        memory.retain_freed_allocations(&facts);
        let memory = release(memory, &freed, &facts);
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            assert_eq!(
                memory.deallocated_heap_allocation_equal_to(&used, &facts, |_| false),
                Some(freed.clone())
            );
            assert_eq!(
                memory.deallocated_heap_allocation_equal_to(
                    &freed.offset_by_bytes(50),
                    &facts,
                    |_| false
                ),
                None
            );
            let _ = facts
                .clone()
                .assume_proposition(equal(place(3_000), freed.offset_by_bytes(8)));
        });
        samples.push(work);
        // A branch copies the graph, then adds an equality and a freed block.
        let ((), fork) = crate::persistent::measure_persistent_work(|| {
            let branch = facts
                .clone()
                .assume_proposition(equal(place(3_001), freed.offset_by_bytes(12)));
            release(memory.clone(), &place(3_001), &branch).retain_freed_allocations(&branch);
        });
        forks.push(fork);
    }
    assert!(
        samples.windows(2).all(|pair| pair[1] <= pair[0] + 48),
        "{samples:?}"
    );
    assert!(
        forks.windows(2).all(|pair| pair[1] <= pair[0] * 2),
        "{forks:?}"
    );
    assert!(
        admissions.windows(2).all(|pair| pair[1] <= pair[0] * 2),
        "{admissions:?}"
    );
}

/// Asks for the freed block a pointer lies in through one comparison, as the
/// pointers compared equal to it and to the block's own pointer grow.
#[test]
fn a_freed_block_is_found_beside_any_number_of_compared_pointers() {
    let place = |id: u64| {
        Address::new(
            AddressBase::ExternalArgument,
            AddressOffset::variable(Variable(997_000 + id)),
        )
    };
    let equal = |left: &Address, right: &Address| {
        Proposition::condition_is(
            StoredConditionTerm::numeric_pointer_address_equal(left, right),
            true,
        )
    };
    let (mut samples, mut admissions) = (Vec::new(), Vec::new());
    for count in [16u64, 64, 256] {
        let (named, used) = (place(0), place(1));
        let freed = named.offset_by_bytes(8);
        let (facts, admission) = crate::instrumentation::measure_deterministic_work(|| {
            let mut facts = PureFactContext::new();
            for index in 0..count {
                facts = facts
                    .assume_proposition(equal(&place(2 + index), &named))
                    .assume_proposition(equal(&used, &place(1_002 + index)));
            }
            facts.assume_proposition(equal(&used, &named.offset_by_bytes(12)))
        });
        admissions.push(admission / count as usize);
        let memory = SymbolicMemory::new()
            .with_heap_allocation_claim(freed.clone(), AllocationSize::int32(int32_literal(8)))
            .expect("a fresh claim")
            .free_heap_block(&freed, &facts)
            .expect("a live block");
        memory.retain_freed_allocations(&facts);
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            for (pointer, found) in [(&used, true), (&place(1_002), true), (&place(2), false)] {
                assert_eq!(
                    memory.deallocated_heap_allocation_equal_to(pointer, &facts, |_| false),
                    found.then(|| freed.clone())
                );
            }
        });
        samples.push(work);
    }
    assert!(
        samples.windows(2).all(|pair| pair[1] <= pair[0] + 48),
        "{samples:?}"
    );
    assert!(
        admissions.windows(2).all(|pair| pair[1] <= pair[0] * 2),
        "{admissions:?}"
    );
}

/// Asks whether a pointer displaced from a freed block through equalities is
/// freed, as the chain of displacements it ends, and its class, grow.
#[test]
fn a_freed_pointer_query_through_displacements_ignores_the_chain_and_the_class() {
    let place = |id: u64| {
        Address::new(
            AddressBase::ExternalArgument,
            AddressOffset::variable(Variable(985_000 + id)),
        )
    };
    let mut samples = Vec::new();
    for count in [16, 64, 256] {
        let mut facts = PureFactContext::new();
        for index in 0..count {
            let alias = Address::symbolic(Variable(986_000 + index));
            for (left, right) in [
                (place(index + 1), place(index).offset_by_bytes(4)),
                (alias, place(1)),
            ] {
                facts = facts.assume_proposition(Proposition::condition_is(
                    StoredConditionTerm::address_equal(&left, &right),
                    true,
                ));
            }
        }
        let freed = place(0);
        let memory = SymbolicMemory::new()
            .with_heap_allocation_claim(freed.clone(), AllocationSize::int32(int32_literal(8)))
            .expect("a fresh claim")
            .free_heap_block(&freed, &facts)
            .expect("a live block");
        let near = Address::symbolic(Variable(986_000));
        let far = place(count);
        let ask = || {
            assert_eq!(
                memory.deallocated_heap_allocation_equal_to(&near, &facts, |_| false),
                Some(freed.clone())
            );
            assert_eq!(
                memory.deallocated_heap_allocation_equal_to(
                    &near.offset_by_bytes(2),
                    &facts,
                    |_| false
                ),
                Some(freed.clone())
            );
            assert_eq!(
                memory.deallocated_heap_allocation_equal_to(&far, &facts, |_| false),
                None
            );
        };
        // The first query files the free.
        ask();
        let ((), work) = crate::instrumentation::measure_deterministic_work(ask);
        samples.push(work);
    }
    assert!(
        samples.windows(2).all(|pair| pair[1] <= pair[0] + 24),
        "{samples:?}"
    );
}

/// Asks whether a call's result points into a held object, as the aliases of
/// that object and the other held objects grow.
#[test]
fn a_live_object_query_ignores_the_aliases_and_the_other_held_objects() {
    let place = |id: u32| {
        Address::new(
            AddressBase::ExternalArgument,
            AddressOffset::variable(Variable(987_000 + u64::from(id))),
        )
    };
    let mut samples = Vec::new();
    for count in [16, 64, 256] {
        let end = Address::symbolic(Variable(988_000));
        let equal = |left: &Address, right: &Address| {
            Proposition::condition_is(StoredConditionTerm::address_equal(left, right), true)
        };
        let mut facts =
            PureFactContext::new().assume_proposition(equal(&end, &place(0).offset_by_bytes(16)));
        let mut held = ResourceContext::new();
        for index in 0..count {
            let alias = Address::symbolic(Variable(988_001 + u64::from(index)));
            facts = facts.assume_proposition(equal(&alias, &place(0)));
            held = held.unchecked_with_fact(ResourceFact::view_memory(
                crate::kernel::test_terms::int32_width_range(place(index), 0, 4, 4),
            ));
        }
        let state = ExecutionState::new().with_resource_context(held);
        let ask = |pointer: &Address| {
            let at_end = FreedPlace {
                start: false,
                end: true,
            };
            crate::kernel::eval::points_into_live_object(&state, pointer, at_end, &facts)
        };
        let unheld = Address::symbolic(Variable(989_000));
        // The first query builds the context's indexes.
        assert!(ask(&end));
        let (answers, work) =
            crate::instrumentation::measure_deterministic_work(|| [ask(&end), ask(&unheld)]);
        assert_eq!(answers, [true, false]);
        samples.push(work);
    }
    assert!(
        samples.windows(2).all(|pair| pair[1] <= pair[0] + 24),
        "{samples:?}"
    );
}

/// Asks for an object held under another name for the pointer, by its bytes or
/// by its allocation, as the names and the other held objects grow.
#[test]
fn an_object_held_under_another_name_is_found_beside_any_others() {
    let place = |id: u64| {
        Address::new(
            AddressBase::ExternalArgument,
            AddressOffset::variable(Variable(985_000 + id)),
        )
    };
    let equal = |left: &Address, right: &Address| {
        Proposition::condition_is(StoredConditionTerm::address_equal(left, right), true)
    };
    let mut samples = Vec::new();
    for count in [16u64, 64, 256] {
        let (cells, block, unheld) = (place(1), place(2), place(3));
        let mut facts = PureFactContext::new();
        for index in 0..count {
            for (name, pointer) in [(10, &cells), (1_010, &block), (2_010, &unheld)] {
                facts = facts.assume_proposition(equal(pointer, &place(name + index)));
            }
        }
        let mut held = ResourceContext::new();
        held.capture_empty_memory_input(&facts);
        for index in 0..count {
            held = held
                .unchecked_with_fact(ResourceFact::view_memory(
                    crate::kernel::test_terms::int32_width_range(place(3_010 + index), 0, 4, 4),
                ))
                .unchecked_with_fact(ResourceFact::own_allocation(place(4_010 + index), 8u32));
        }
        let held = held
            .unchecked_with_fact(ResourceFact::view_memory(
                crate::kernel::test_terms::int32_width_range(place(10), 0, 1, 4),
            ))
            .unchecked_with_fact(ResourceFact::own_allocation(place(1_010), 8u32));
        let state = ExecutionState::new().with_resource_context(held);
        let ask = |pointer: &Address| {
            let at_end = FreedPlace {
                start: false,
                end: true,
            };
            crate::kernel::eval::points_into_live_object(&state, pointer, at_end, &facts)
        };
        let ask = || [&cells, &block, &unheld].map(ask);
        // The first queries build the context's indexes.
        assert_eq!(ask(), [true, true, false]);
        let (answers, work) = crate::instrumentation::measure_deterministic_work(ask);
        assert_eq!(answers, [true, true, false]);
        samples.push(work);
    }
    assert!(
        samples.windows(2).all(|pair| pair[1] <= pair[0] + 48),
        "{samples:?}"
    );
}

/// Follows a pointer read back across the last of many frees, as the frees
/// and the other cells held across them grow.
#[test]
fn a_read_is_followed_before_a_free_without_reading_the_other_frees_or_cells() {
    let mut samples = Vec::new();
    for count in [4, 32, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let cell = Address::symbolic(Variable(965_000));
        let view = |base: Address| {
            ResourceFact::view_memory(crate::kernel::test_terms::int32_width_range(base, 0, 1, 8))
        };
        let kept = (0..count).fold(
            ResourceContext::new().unchecked_with_fact(view(cell.clone())),
            |kept, index| {
                kept.unchecked_with_fact(view(Address::symbolic(Variable(967_000 + index))))
            },
        );
        let block = |index| {
            Address::new(
                AddressBase::Heap(966_000 + index),
                AddressOffset::constant(0),
            )
        };
        let memory = (0..count).fold(SymbolicMemory::new(), |memory, index| {
            memory
                .with_heap_allocation_claim(block(index), AllocationSize::int32(4))
                .unwrap()
        });
        let facts = PureFactContext::new();
        let mut state = ExecutionState::new()
            .with_memory(memory)
            .with_resource_context(kept.clone());
        for index in 0..count {
            let memory = state
                .memory()
                .clone()
                .free_heap_block_with_owned_frame(&block(index), &facts, &kept)
                .expect("a live block");
            let mut next = state.clone().with_memory(memory);
            next.note_kept_since(&state, &kept);
            state = next;
        }
        let read_at = |state: &ExecutionState, cell: &Address| {
            let version = state.program_point().pointer_read_point(cell);
            crate::kernel::Load::at(version, cell).address()
        };
        // A store beside them is one more step, crossed the same way.
        let [held, written] = [965_001, 965_002].map(|id| Address::symbolic(Variable(id)));
        let mut kept = kept;
        for owned in [&held, &written] {
            kept = kept.unchecked_with_fact(ResourceFact::own_memory(
                crate::kernel::test_terms::int32_width_range(owned.clone(), 0, 1, 8),
            ));
        }
        let before = state.clone().with_resource_context(kept);
        let value = ProgramValue::pointer(Address::symbolic(Variable(965_003)));
        let mut stored = before
            .clone()
            .with_memory(before.memory().clone().store(written.clone(), value));
        stored.note_kept_by_store(&before, written.clone(), 8);
        let [read, overwritten] = [&held, &written].map(|cell| read_at(&stored, cell));
        assert!(
            stored
                .read_before_kept(&overwritten, &mut None, &facts)
                .is_none()
        );
        let (crossed, store_work) = crate::instrumentation::measure_deterministic_work(|| {
            stored.read_before_kept(&read, &mut None, &facts)
        });
        assert!(crossed.is_some());
        let read = read_at(&state, &cell);
        // The first query builds the context's access index.
        assert!(state.read_before_kept(&read, &mut None, &facts).is_some());
        let (before, work) = crate::instrumentation::measure_deterministic_work(|| {
            state.read_before_kept(&read, &mut None, &facts)
        });
        assert!(before.is_some_and(|(before, _)| before != read));
        samples.push(work + store_work);
    }
    assert!(
        samples.windows(2).all(|pair| pair[1] <= pair[0] + 24),
        "{samples:?}"
    );
}

/// A free asks of every cell still held whether some entry holds it. One the
/// caller owns is answered by its owner: a search for views first made many
/// frees in a row cost twice as much.
#[test]
fn a_free_finds_the_owner_of_a_kept_cell_without_a_view_search() {
    // Each measurement starts cold, as after a free.
    let work = |count: u64, found: &dyn Fn(&ResourceContext, &Address) -> bool| {
        let _session = crate::kernel::VerificationSession::enter();
        let cell = |index| Address::symbolic(Variable(968_000 + index));
        let held = (0..count).fold(ResourceContext::new(), |held, index| {
            held.unchecked_with_fact(ResourceFact::own_memory(
                crate::kernel::test_terms::int32_width_range(cell(index), 0, 1, 8),
            ))
        });
        let (all, work) = crate::instrumentation::measure_deterministic_work(|| {
            (0..count).all(|index| found(&held, &cell(index)))
        });
        assert!(all && work > 0);
        work
    };
    let facts = PureFactContext::new();
    let extent = crate::kernel::AccessExtent::Bytes(8);
    for count in [16, 32, 64, 128] {
        let owner = work(count, &|held, cell| {
            held.owned_memory_member_covering_extent(cell, extent, &facts)
                .is_some()
        });
        let whole = work(count, &|held, cell| {
            held.holds_whole_access(cell, extent, &facts)
        });
        assert!(
            whole <= owner,
            "{count} kept cells: {whole} against {owner}"
        );
    }
}
