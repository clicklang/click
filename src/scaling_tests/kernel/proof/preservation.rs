use super::*;

#[test]
fn viewability_preservation_checks_only_the_selected_transition_and_facts() {
    for entry_present in [false, true] {
        let costs = [4, 16, 64, 256].map(|size| {
            let _session = crate::kernel::VerificationSession::enter();
            let pointer = Address::symbolic(Variable(8_530_000));
            let range = crate::kernel::test_terms::wide_range(
                pointer.clone(),
                crate::kernel::test_terms::uint64_literal(0),
                crate::kernel::test_terms::int32_var(Variable(8_530_001)),
                1,
            );
            let mut memory = SymbolicMemory::new();
            let mut ambient = Vec::new();
            for i in 0..size {
                // Grow the same range's history and unrelated facts together.
                ambient.push(range.loadable_fact(&memory, Default::default()));
                let other = Address::symbolic(Variable(8_531_000 + i));
                ambient.push(
                    crate::kernel::test_terms::int32_literal_range(other, 0, 1)
                        .loadable_fact(&memory, Default::default()),
                );
                memory = memory.store(pointer.clone(), crate::kernel::int32(i as u32));
            }
            let before = ExecutionState::new().with_memory(memory);
            let declaration = crate::kernel::program_declare("result", ProgramType::Int32);
            let paths = crate::kernel::eval::execute_execution_statement_paths(
                &before,
                &declaration,
                &PureFactContext::new(),
                ExecutionContext::verify_loops(&ExecutionEnvironment::new()),
                &mut ExecutionBudget::default(),
            )
            .unwrap();
            let StatementOutcome::Normal(after) = &paths[0].outcome else {
                panic!("expected a local declaration");
            };
            let footprint = crate::kernel::RegionFootprint::statement_transition(
                "declaration".into(),
                &declaration,
                &before,
                after,
            );
            let separation = Proposition::ResourceSeparate {
                left: Box::new(Resource::Footprint(footprint)),
                right: Box::new(Resource::Memory(range.clone())),
            };
            let goal = range.loadable_fact(after.memory(), Default::default());
            ambient.push(separation.clone());
            if entry_present {
                ambient.push(range.loadable_fact(before.memory(), Default::default()));
            }
            let facts = crate::kernel::proof::PureFactStore::from_ordered(&ambient);
            let (result, cost) = crate::instrumentation::measure_deterministic_work(|| {
                apply(&separation, None, &goal, None, |p| facts.contains(p))
            });
            if entry_present {
                result.unwrap();
            } else {
                assert_eq!(
                    result.unwrap_err(),
                    "preserve requires viewability at the footprint entry"
                );
            }
            assert!(cost > 0);
            cost
        });
        assert_eq!(costs, [costs[0]; 4], "entry_present={entry_present}");
    }
}

#[test]
fn preservation_does_not_walk_prior_memory_history() {
    for cached in [false, true] {
        let costs = [4, 16, 64, 256].map(|history| {
            let _session = crate::kernel::VerificationSession::enter();
            let (mut preservation, goal) = tests::fixture(history, cached);
            let reversed = mirrored_equality_leaf(&goal).expect("pointer equality");
            let (_, cost) = crate::instrumentation::measure_deterministic_work(|| {
                assert_eq!(preservation.apply(|_| true).unwrap(), goal);
                preservation.result = reversed.clone();
                assert_eq!(preservation.apply(|_| true).unwrap(), reversed);
            });
            assert!(cost > 0);
            cost
        });
        assert!(
            costs.iter().all(|cost| *cost == costs[0]),
            "cached={cached}: {costs:?}"
        );
    }
}

#[test]
fn preservation_work_is_linear_in_explicit_steps() {
    let costs = [1u64, 4, 16, 64].map(|length| {
        let _session = crate::kernel::VerificationSession::enter();
        let (preservation, goal) = tests::fixture(4, false);
        let (_, cost) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..length {
                assert_eq!(preservation.apply(|_| true).unwrap(), goal);
            }
        });
        (length, cost)
    });
    assert!(costs[0].1 > 0);
    assert!(costs.windows(2).all(|p| p[1].1 == p[0].1 * 4), "{costs:?}");
}

fn observed_word_goal(
    after: &ProgramPoint,
    before: &ProgramPoint,
    address: &Address,
    value_type: ProgramType,
) -> Proposition {
    let words = [after, before].map(|point| {
        let value = tests::observe_point(point, address, value_type);
        let (format, root) = value.written_integer_root().unwrap();
        if value_type == ProgramType::UInt8 {
            assert_eq!(format, MachineIntegerType::UInt8);
            crate::kernel::test_terms::machine_cast(format, MachineIntegerType::Int32, root.clone())
        } else {
            assert_eq!(format, MachineIntegerType::Int32);
            root.clone()
        }
    });
    Proposition::condition_is(
        StoredConditionTerm::written_machine_comparison(
            MachineIntegerType::Int32,
            crate::kernel::CompareRelation::Equal,
            words.each_ref().map(MachineOperandView::Shared),
        ),
        true,
    )
}

#[test]
fn preservation_scalar_names_do_not_walk_prior_memory_history() {
    for value_type in [ProgramType::Int32, ProgramType::UInt8] {
        let costs = [4, 16, 64, 256].map(|history| {
            let _session = crate::kernel::VerificationSession::enter();
            let (mut preservation, _) = tests::fixture(history, false);
            let (before, after) = preservation.points();
            let (before, after) = (before.clone(), after.clone());
            let proposition = &mut preservation.separation;
            let Proposition::ResourceSeparate { right, .. } = proposition else {
                unreachable!()
            };
            let Resource::Memory(range) = right.as_ref() else {
                unreachable!()
            };
            let address = range.start_pointer();
            **right = Resource::Memory(crate::kernel::test_terms::int32_width_range(
                address.clone(),
                0,
                1,
                value_type.byte_width(),
            ));
            // A byte read is compared through its `int32` widening, as C
            // promotes it.
            let goal = observed_word_goal(&after, &before, &address, value_type);
            preservation.result = goal.clone();
            let (result, cost) =
                crate::instrumentation::measure_deterministic_work(|| preservation.apply(|_| true));
            assert_eq!(result.unwrap(), goal);
            if value_type == ProgramType::UInt8 {
                // A one-byte separation must not preserve a four-byte read,
                // even when both read types are present at the same address.
                let wider = observed_word_goal(&after, &before, &address, ProgramType::Int32);
                preservation.result = wider;
                assert!(
                    preservation
                        .apply(|fact| fact == &preservation.separation)
                        .is_err()
                );
            }
            cost
        });
        assert!(costs[0] > 0);
        assert!(costs.iter().all(|cost| *cost == costs[0]), "{costs:?}");
    }
}

#[test]
fn preservation_uses_selected_observations_without_scanning_the_registry() {
    let costs = [4, 16, 64, 256].map(|unrelated| {
        let _session = crate::kernel::VerificationSession::enter();
        let (preservation, goal) = tests::fixture(2, false);
        let memory = SymbolicMemory::new();
        for index in 0..unrelated {
            tests::observe(
                &memory,
                &Address::symbolic(Variable(8_410_000 + index)),
                ProgramType::Int32.ptr(),
            );
        }
        let (result, cost) =
            crate::instrumentation::measure_deterministic_work(|| preservation.apply(|_| true));
        assert_eq!(result.unwrap(), goal);
        cost
    });
    assert!(costs[0] > 0);
    assert!(costs.iter().all(|cost| *cost == costs[0]), "{costs:?}");
}

#[test]
fn interior_preservation_work_ignores_range_size_and_memory_history() {
    for inside in [true, false] {
        let costs = [4, 16, 64, 256].map(|size| {
            let _session = crate::kernel::VerificationSession::enter();
            let (mut preservation, _) = tests::fixture(size, false);
            let base = Address::symbolic(Variable(8_310_000));
            let address = base.offset_by_bytes(4 * (size as u32 - u32::from(inside)));
            let (before, after) = preservation.points();
            let goal = observed_word_goal(after, before, &address, ProgramType::Int32);
            let Proposition::ResourceSeparate { right, .. } = &mut preservation.separation else {
                unreachable!()
            };
            **right = Resource::Memory(crate::kernel::test_terms::int32_literal_range(
                base,
                0,
                size as u32,
            ));
            preservation.result = goal.clone();
            let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
                preservation.apply(|fact| fact == &preservation.separation)
            });
            if inside {
                assert_eq!(result.unwrap(), goal);
            } else {
                assert!(result.is_err());
            }
            work
        });
        assert!(costs[0] > 0);
        assert!(costs.iter().all(|cost| *cost == costs[0]), "{costs:?}");
    }
}

#[test]
fn footprint_records_ownership_exchanges_but_ignores_cached_expansions() {
    let sample = |ambient, refreshes| {
        let _session = crate::kernel::VerificationSession::enter();
        let owner = ResourceFact::own_composite("owner".into(), vec![]);
        let exchanged = ResourceFact::own_composite("exchanged".into(), vec![]);
        let mut resources =
            ResourceContext::new().unchecked_with_facts([owner.clone(), exchanged.clone()]);
        for index in 0..ambient {
            resources = resources
                .unchecked_with_fact(ResourceFact::own_token(format!("other_{index}"), vec![]));
        }
        let entry = ExecutionState::new()
            .begin_function_entry_memory()
            .with_resource_context(resources.clone());
        for _ in 0..refreshes {
            resources = resources.with_cached_supported_expansion(&owner, vec![]);
        }
        resources = resources
            .without_exact_representation(&exchanged)
            .unwrap()
            .unchecked_with_fact(exchanged.clone());
        let exit = entry.clone().with_resource_context(resources);
        let (footprint, work) = crate::instrumentation::measure_deterministic_work(|| {
            crate::kernel::RegionFootprint::transition("call".into(), &entry, &exit)
        });
        assert!(footprint.complete);
        assert_eq!(footprint.members.len(), 1);
        assert_eq!(footprint.members.front(), Some(exchanged.resource()));
        work
    };
    // One history step per cache refresh, independent of the ambient owners.
    let baseline = sample(0, 0);
    for size in [4, 16, 64, 256] {
        assert_eq!(sample(size, 0), baseline);
        assert_eq!(sample(size, size), baseline + size);
    }
}

#[test]
fn region_footprint_preservation_does_not_walk_prior_memory_history() {
    let costs = [4, 16, 64, 256].map(|history| {
        let _session = crate::kernel::VerificationSession::enter();
        let (original, goal) = tests::fixture(history, false);
        let (before, after) = original.points();
        let entry = ExecutionState::at_point(before);
        let exit = ExecutionState::at_point(after);
        let (footprint, recording_cost) =
            crate::instrumentation::measure_deterministic_work(|| {
                crate::kernel::RegionFootprint::transition(
                    "statement(0).footprint".into(),
                    &entry,
                    &exit,
                )
            });
        let Proposition::ResourceSeparate { right, .. } = &original.separation else {
            unreachable!()
        };
        let separation = Proposition::ResourceSeparate {
            left: Box::new(Resource::Footprint(footprint)),
            right: right.clone(),
        };
        let preservation = tests::Preservation {
            separation,
            field: None,
            result: goal.clone(),
        };
        let (result, application_cost) =
            crate::instrumentation::measure_deterministic_work(|| preservation.apply(|_| true));
        assert_eq!(result.unwrap(), goal);
        (recording_cost, application_cost)
    });
    assert!(costs.windows(2).all(|pair| pair[0] == pair[1]), "{costs:?}");
}

#[test]
fn shared_branch_write_footprint_uses_only_its_arm_endpoints() {
    let costs = [4, 16, 64, 256].map(|history| {
        let _session = crate::kernel::VerificationSession::enter();
        let mut memory = SymbolicMemory::new();
        for index in 0..history {
            memory = memory.store(
                Address::symbolic(Variable(8_541_000 + index)),
                crate::kernel::int32(0),
            );
        }
        let entry = ExecutionState::new().with_memory(memory);
        let target = Address::symbolic(Variable(8_540_000));
        let arm = |address: &Address, value| {
            let exit = entry.clone().with_memory(
                entry
                    .memory()
                    .clone()
                    .store(address.clone(), crate::kernel::int32(value)),
            );
            let footprint =
                crate::kernel::RegionFootprint::transition("arm write".into(), &entry, &exit);
            (exit, footprint)
        };
        let (left, left_effect) = arm(&target, 1);
        let (right, right_effect) = arm(&target, 2);
        let (other, other_effect) = arm(&Address::symbolic(Variable(8_540_001)), 2);
        let (joined, cost) = crate::instrumentation::measure_deterministic_work(|| {
            crate::kernel::RegionFootprint::shared_branch_write(
                "branch".into(),
                &entry,
                &left,
                [(&left, Some(&left_effect)), (&right, Some(&right_effect))],
            )
        });
        assert_eq!(joined.unwrap().members, left_effect.members);
        assert!(
            crate::kernel::RegionFootprint::shared_branch_write(
                "branch".into(),
                &entry,
                &left,
                [(&left, Some(&left_effect)), (&other, Some(&other_effect))],
            )
            .is_none()
        );
        cost
    });
    assert_eq!(costs, [costs[0]; 4]);
}

#[test]
fn simple_footprint_separation_does_not_walk_a_region_sequence() {
    let costs = [4, 16, 64, 256].map(|length| {
        let _session = crate::kernel::VerificationSession::enter();
        let state = ExecutionState::new();
        let leaf = crate::kernel::RegionFootprint::transition(
            "statement(0).footprint".into(),
            &state,
            &state,
        );
        let members = (0..length)
            .map(|_| Resource::Footprint(leaf.clone()))
            .collect();
        let region = Resource::Footprint(crate::kernel::RegionFootprint::sequence(
            "function.footprint".into(),
            &state,
            &state,
            members,
            true,
        ));
        let kept = Resource::Memory(crate::kernel::test_terms::int32_literal_range(
            Address::symbolic(Variable(8_390_100)),
            0,
            1,
        ));
        let (result, cost) = crate::instrumentation::measure_deterministic_work(|| {
            crate::kernel::region_footprint::separate_using(&region, &kept, &PureFactContext::new())
        });
        assert!(
            !result,
            "a multi-transition region needs explicit composition"
        );
        cost
    });
    assert!(costs.iter().all(|cost| *cost == costs[0]), "{costs:?}");
}

#[test]
fn selected_footprint_separations_are_linear_with_one_shared_address_bucket() {
    let costs = [4u64, 16, 64, 256].map(|count| {
        let _session = crate::kernel::VerificationSession::enter();
        let state = ExecutionState::new().begin_function_entry_memory();
        let range = |index: u64| {
            crate::kernel::test_terms::int32_width_range(
                Address::new(
                    AddressBase::ExternalArgument,
                    AddressOffset::variable(Variable(8_391_000 + index)),
                ),
                0,
                4,
                1,
            )
        };
        let kept = Resource::Memory(range(1000));
        let ranges = (0..count).map(range).collect::<Vec<_>>();
        let facts = ranges.iter().fold(PureFactContext::new(), |facts, range| {
            facts.assume_proposition(Proposition::ResourceSeparate {
                left: Box::new(Resource::Memory(range.clone())),
                right: Box::new(kept.clone()),
            })
        });
        // One call that may write every range: its step is the region.
        let called = state
            .clone()
            .with_memory(state.memory().clone().with_call_memory_havoc(
                Variable(8_390_999),
                &ranges,
                &PureFactContext::new(),
                None,
            ));
        let footprint = Resource::Footprint(crate::kernel::RegionFootprint::transition(
            "region(0).footprint".into(),
            &state,
            &called,
        ));
        let (separate, cost) = crate::instrumentation::measure_deterministic_work(|| {
            crate::kernel::region_footprint::separate_using(&footprint, &kept, &facts)
        });
        assert!(separate);
        assert!(cost > 0);
        (count, cost)
    });
    for pair in costs.windows(2) {
        assert!(pair[1].1 <= pair[0].1 * 5, "{costs:?}");
    }
}

#[test]
fn separation_from_an_unnamed_write_looks_up_one_kept_range() {
    let costs = [4u64, 16, 64, 256].map(|count| {
        let _session = crate::kernel::VerificationSession::enter();
        let state = ExecutionState::new().begin_function_entry_memory();
        // One symbolic length, so no range has a constant extent.
        let range = |index: u64, end: Variable| {
            crate::kernel::test_terms::int32_width_range(
                Address::symbolic(Variable(8_392_000 + index)),
                0,
                crate::kernel::test_terms::int32_var(end),
                4,
            )
        };
        let length = Variable(8_394_000);
        let shorter = Variable(8_394_001);
        let caller = (0..count).fold(ResourceContext::new(), |held, index| {
            held.unchecked_with_fact(ResourceFact::own_memory(range(index, length)))
        });
        let none = PureFactContext::new();
        let kept = crate::kernel::functions::call_kept_ownership(
            &caller,
            &std::sync::Arc::from([]),
            &none,
        );
        let called = state
            .clone()
            .with_memory(state.memory().clone().with_call_memory_havoc(
                Variable(8_391_999),
                &[MemoryRange::unnamed_footprint()],
                &none,
                Some(&kept),
            ));
        let footprint = Resource::Footprint(crate::kernel::RegionFootprint::transition(
            "region(0).footprint".into(),
            &state,
            &called,
        ));
        let separate = |range: MemoryRange, facts: &PureFactContext| {
            crate::kernel::region_footprint::separate_using(
                &footprint,
                &Resource::Memory(range),
                facts,
            )
        };
        // Part of a kept range needs its containment stated.
        let part = range(1, shorter);
        let contained = none
            .clone()
            .assume_proposition(Proposition::ResourceContains {
                parent: Box::new(Resource::Memory(range(1, length).byte_normalized())),
                child: Box::new(Resource::Memory(part.byte_normalized())),
            });
        let (results, cost) = crate::instrumentation::measure_deterministic_work(|| {
            [
                separate(range(1, length), &none),
                separate(part.clone(), &contained),
                separate(part.clone(), &none),
                separate(range(1_000, length), &none),
            ]
        });
        assert_eq!(results, [true, true, false, false]);
        cost
    });
    assert!(costs[0] > 0);
    assert!(costs.iter().all(|cost| *cost == costs[0]), "{costs:?}");
}

#[test]
fn two_footprints_do_not_expand_into_a_cartesian_product() {
    let costs = [4u64, 16, 64, 256].map(|count| {
        let _session = crate::kernel::VerificationSession::enter();
        let state = ExecutionState::new();
        let resources = (0..count).fold(state.resources().clone(), |resources, index| {
            resources.unchecked_with_fact(ResourceFact::own_token(
                format!("changed_{index}"),
                Vec::new(),
            ))
        });
        let after = state.clone().with_resource_context(resources);
        let tokens = Resource::Footprint(crate::kernel::RegionFootprint::transition(
            "region(0).footprint".into(),
            &state,
            &after,
        ));
        let memory = Resource::Footprint(crate::kernel::RegionFootprint::transition(
            "region(1).footprint".into(),
            &state,
            &state,
        ));
        let (result, cost) = crate::instrumentation::measure_deterministic_work(|| {
            crate::kernel::region_footprint::separate_using(
                &tokens,
                &memory,
                &PureFactContext::new(),
            )
        });
        assert!(
            !result,
            "a simple step must not compare every pair of effects"
        );
        cost
    });
    assert!(costs[0] > 0);
    assert!(costs.iter().all(|cost| *cost == costs[0]), "{costs:?}");
}

#[test]
fn selected_resource_field_preservation_does_not_scan_ambient_instances() {
    let costs = [4, 16, 64, 256].map(|size| {
        let _session = crate::kernel::VerificationSession::enter();
        let (preservation, goal) = tests::resource_fixture(size);
        let (result, work) =
            crate::instrumentation::measure_deterministic_work(|| preservation.apply(|_| true));
        assert_eq!(result.unwrap(), goal);
        work
    });
    assert!(costs[0] > 0);
    assert!(costs.iter().all(|work| *work == costs[0]), "{costs:?}");
}

#[test]
fn selected_resource_field_preservation_does_not_walk_instance_history() {
    let costs = [4, 16, 64, 256].map(|history| {
        let _session = crate::kernel::VerificationSession::enter();
        let (preservation, goal) = tests::resource_history_fixture(history);
        let (result, work) =
            crate::instrumentation::measure_deterministic_work(|| preservation.apply(|_| true));
        assert_eq!(result.unwrap(), goal);
        work
    });
    assert!(costs[0] > 0);
    assert!(costs.iter().all(|work| *work == costs[0]), "{costs:?}");
}

#[test]
fn one_abstract_cell_keeps_the_input_value_across_one_separate_call() {
    use crate::kernel::{KernelType, StoredAlgebraicTerm, TypeParameterName};

    let work = [1, 16, 128].map(|size| {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = TypeParameterName::intern("Payload");
        let cell = Address::symbolic(Variable(8_532_000));
        let other = Address::symbolic(Variable(8_532_001));
        let object = MemoryRange::access(cell.clone(), ProgramType::Parameter(ty));
        let write = crate::kernel::test_terms::int32_literal_range(other.clone(), 0, 1);
        let facts = PureFactContext::new().assume_proposition(Proposition::ResourceSeparate {
            left: Box::new(Resource::Memory(object.clone())),
            right: Box::new(Resource::Memory(write.clone())),
        });
        let value =
            |n| KernelTerm::variable(KernelType::Algebraic(ty.algebraic_type()), Variable(n));
        let term = |root| Term::Algebraic(StoredAlgebraicTerm::from_root(root).unwrap());
        let mut state = ExecutionState::new().begin_function_entry_memory();
        let store = |state: ExecutionState, root: KernelTerm| {
            let memory = state
                .memory()
                .clone()
                .store_retained(cell.clone(), root.into());
            state.with_memory(memory)
        };
        for i in 0..size {
            state = store(state, value(8_533_000 + i));
        }
        let stored = value(8_534_000);
        state = store(state, stored.clone());
        let call = |writes: &[MemoryRange]| {
            let mut result = state.clone();
            result.stage_memory(state.memory().clone().with_call_memory_havoc(
                Variable(8_534_001),
                writes,
                &PureFactContext::new(),
                None,
            ));
            result.complete_staged_memory_as_call_effect(None, &[]);
            result.program_point().for_exact_read()
        };
        let read = |point, address: &Address| {
            term(KernelTerm::algebraic_read(
                ty.algebraic_type(),
                point,
                address.shared().clone(),
            ))
        };
        let after = call(std::slice::from_ref(&write));
        let before = read(state.program_point().for_exact_read(), &cell);
        let left = read(after.clone(), &cell);
        let right = term(stored);
        let goal = Proposition::Equal(left.clone(), right.clone());
        let reversed = Proposition::Equal(right.clone(), left.clone());
        let old = Proposition::Equal(left.clone(), term(value(8_533_000)));
        let original = Proposition::Equal(left, before);
        let wrong_cell = Proposition::Equal(read(after, &other), right.clone());
        let overlap = Proposition::Equal(read(call(&[write, object]), &cell), right);
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(separate_call_read(&goal, &facts));
            assert!(separate_call_read(&reversed, &facts));
            assert!(separate_call_read(&original, &facts));
            assert!(!separate_call_read(&goal, &PureFactContext::new()));
            assert!(!separate_call_read(&old, &facts));
            assert!(!separate_call_read(&wrong_cell, &facts));
            assert!(!separate_call_read(&overlap, &facts));
        });
        work
    });
    assert!(
        work[0] > 0 && work.iter().all(|cost| *cost <= work[0] + 8),
        "{work:?}"
    );
}

#[test]
fn a_call_preserves_only_the_same_integer_cell_outside_all_its_writes() {
    use crate::kernel::test_terms::int32_read;

    fn work(history: u64, writes: u64) -> usize {
        let _session = crate::kernel::VerificationSession::enter();
        let field = Address::symbolic(Variable(8_538_000));
        let other = |i| Address::symbolic(Variable(8_539_000 + i));
        let range =
            |address: &Address, bytes| MemoryRange::of_access(address, AccessExtent::Bytes(bytes));
        let apart = |bytes, i, written| Proposition::ResourceSeparate {
            left: Box::new(Resource::Memory(range(&field, bytes))),
            right: Box::new(Resource::Memory(range(&other(i), written))),
        };
        let mut entry = ExecutionState::new().begin_function_entry_memory();
        let mut facts = PureFactContext::new();
        // Grow the path and the separation index independently of the
        // number of live cells the test has to construct.
        let scratch = other(writes + history);
        for i in writes..writes + history {
            let memory = entry
                .memory()
                .clone()
                .store(scratch.clone(), crate::kernel::int32(i as u32));
            entry = entry.with_memory(memory);
            facts = facts.assume_proposition(apart(4, i, 8));
        }
        let changed: Vec<_> = (0..writes).map(|i| range(&other(i), 8)).collect();
        let call = |mut state: ExecutionState| {
            state.stage_memory(state.memory().clone().with_call_memory_havoc(
                Variable(8_540_000),
                &changed,
                &facts,
                None,
            ));
            state.complete_staged_memory_as_call_effect(None, &[]);
            state
        };
        // The call starts with an extra name for an existing input cell.
        // Replacing that observation with a write cannot frame the field.
        let named = entry
            .memory()
            .clone()
            .materialize_named_cell(other(0), crate::kernel::test_terms::int32_literal_value(3));
        let observed = entry
            .clone()
            .with_materialized_memory_at_current_point(named);
        assert_eq!(observed.program_point_id(), entry.program_point_id());
        assert_ne!(observed.memory(), entry.memory());
        let effect = call(observed);
        let store = entry
            .memory()
            .clone()
            .store(field.clone(), crate::kernel::int32(7));
        let overwritten = call(
            entry
                .clone()
                .with_materialized_memory_at_current_point(store),
        );
        let mut exit = effect.clone();
        exit.stage_memory(
            effect
                .memory()
                .clone()
                .with_initialized_object(&other(0), 8),
        );
        exit.complete_staged_memory_at_new_point();
        let read = |state: &ExecutionState, address: &Address| {
            int32_read(state.program_point().for_exact_read(), address.clone())
        };
        let equal = |words: [KernelTerm; 2]| {
            Proposition::condition_is(
                StoredConditionTerm::written_machine_comparison(
                    MachineIntegerType::Int32,
                    CompareRelation::Equal,
                    words.each_ref().map(MachineOperandView::Shared),
                ),
                true,
            )
        };
        let input = read(&entry, &field);
        let output = read(&effect, &field);
        let goal = equal([output.clone(), input.clone()]);
        let unverified = equal([read(&overwritten, &field), input.clone()]);
        let initialized = equal([read(&exit, &field), output.clone()]);
        for i in 1..writes {
            facts = facts.assume_proposition(apart(4, i, 8));
        }
        for partial in [apart(1, 0, 8), apart(4, 0, 4)] {
            let partial = facts.clone().assume_proposition(partial);
            assert!(!separate_call_read(&goal, &partial));
            assert!(!separate_call_read(&initialized, &partial));
        }
        let facts = facts.assume_proposition(apart(4, 0, 8));
        let wrong = equal([output.clone(), read(&entry, &other(0))]);
        let overlap = equal([read(&exit, &other(0)), read(&effect, &other(0))]);
        let reversed = equal([input, output]);
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(separate_call_read(&goal, &facts));
            assert!(separate_call_read(&reversed, &facts));
            assert!(separate_call_read(&initialized, &facts));
            assert!(!separate_call_read(&unverified, &facts));
            assert!(!separate_call_read(&wrong, &facts));
            assert!(!separate_call_read(&overlap, &facts));
        });
        work
    }
    let ambient = [1, 16, 128].map(|history| work(history, 2));
    assert!(
        ambient[0] > 0 && ambient.iter().all(|n| *n <= ambient[0] + 8),
        "{ambient:?}"
    );
    let costs = [1, 4, 16].map(|writes| work(4, writes));
    assert!(
        costs.windows(2).all(|p| p[1] > p[0] && p[1] <= 4 * p[0]),
        "{costs:?}"
    );
}

// The caller's read after the release must name the very same cell as the
// returned resource at the effect. Only this call's exit log can justify it.
#[test]
fn call_exit_checks_the_whole_cell_against_each_released_allocation() {
    use crate::kernel::{StoredAlgebraicTerm, TypeApplication, ValueLayout, ValueLayouts};

    fn work(history: u64, releases: u64) -> (usize, usize) {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = AlgebraicType::primitive(TypeApplication::new("frame::Header".into(), vec![]));
        let layout = ValueLayout {
            size: 24,
            alignment: 8,
        };
        let _layouts = ValueLayouts::new([(ty.clone(), layout)]).unwrap().enter();
        let cell = Address::symbolic(Variable(8_535_000));
        let other = |i| Address::symbolic(Variable(8_536_000 + i));
        let range = |base: &Address, bytes| AllocationSize::int32(bytes).byte_range(base.clone());
        let apart = |left, right| Proposition::ResourceSeparate {
            left: Box::new(Resource::Memory(left)),
            right: Box::new(Resource::Memory(right)),
        };
        let header = MemoryRange::of_access(&cell, AccessExtent::of_algebraic(&ty));
        let mut facts = PureFactContext::new();
        let mut entry = ExecutionState::new().begin_function_entry_memory();
        for i in 0..history {
            let memory = entry
                .memory()
                .clone()
                .store(cell.clone(), crate::kernel::int32(i as u32));
            entry = entry.with_memory(memory);
            facts = facts.assume_proposition(apart(header.clone(), range(&other(releases + i), 4)));
        }
        let mut effect = entry.clone();
        effect.stage_memory(entry.memory().clone().with_call_memory_havoc(
            Variable(8_537_000),
            std::slice::from_ref(&header),
            &facts,
            None,
        ));
        effect.complete_staged_memory_as_call_effect(None, &[]);
        let mut exit = effect.clone();
        for i in 0..releases {
            let pointer = other(i);
            let size = AllocationSize::int32(4);
            let memory = exit
                .memory()
                .clone()
                .with_heap_allocation_claim(pointer.clone(), size.clone())
                .unwrap();
            exit.stage_memory(if i % 2 == 0 {
                memory.free_heap_block(&pointer, &facts).unwrap()
            } else {
                memory.retire_contract_heap_allocation_claim(&pointer, &size, &facts)
            });
            // Withhold the oldest separation until the last check.
            if i != 0 {
                facts = facts.assume_proposition(apart(header.clone(), range(&pointer, 4)));
            }
        }
        exit.complete_staged_memory_at_new_point();
        let read = |state: &ExecutionState, address: &Address| {
            let root = KernelTerm::algebraic_read(
                ty.clone(),
                state.program_point().for_exact_read(),
                address.shared().clone(),
            );
            Term::Algebraic(StoredAlgebraicTerm::from_root(root).unwrap())
        };
        let before = read(&effect, &cell);
        let after = read(&exit, &cell);
        let goal = Proposition::Equal(after.clone(), before.clone());
        for (observed, released) in [(8, 4), (24, 1)] {
            let partial = facts
                .clone()
                .assume_proposition(apart(range(&cell, observed), range(&other(0), released)));
            assert!(!separate_call_read(&goal, &partial));
        }
        let facts = facts.assume_proposition(apart(header, range(&other(0), 4)));
        let wrong_cell = Proposition::Equal(after.clone(), read(&effect, &other(0)));
        let stale = Proposition::Equal(after.clone(), read(&entry, &cell));
        let reversed = Proposition::Equal(before, after);
        let (_, miss) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(!separate_call_read(&wrong_cell, &facts));
        });
        let (_, cost) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(separate_call_read(&goal, &facts));
            assert!(separate_call_read(&reversed, &facts));
            assert!(!separate_call_read(&stale, &facts));
        });
        (cost, miss)
    }

    let ambient = [1, 16, 128].map(|history| work(history, 2).0);
    assert!(
        ambient[0] > 0 && ambient.iter().all(|n| *n <= ambient[0] + 8),
        "{ambient:?}"
    );
    let costs = [1, 4, 16].map(|n| work(4, n));
    assert!(
        costs.iter().all(|(_, miss)| *miss == costs[0].1),
        "{costs:?}"
    );
    let costs = costs.map(|(cost, _)| cost);
    assert!(
        costs.windows(2).all(|p| p[1] > p[0] && p[1] <= 4 * p[0]),
        "{costs:?}"
    );
}

#[test]
fn abstract_memory_preservation_does_not_walk_read_history() {
    let costs = [4, 16, 64, 256].map(|history| {
        let _session = crate::kernel::VerificationSession::enter();
        let (preservation, goal) = tests::abstract_fixture(history);
        let (result, work) =
            crate::instrumentation::measure_deterministic_work(|| preservation.apply(|_| true));
        assert_eq!(result.unwrap(), goal);
        work
    });
    assert!(costs[0] > 0);
    assert!(costs.iter().all(|work| *work == costs[0]), "{costs:?}");
}

#[test]
fn definedness_preservation_ignores_history_and_ambient_facts() {
    let costs = [4, 16, 64, 256].map(|size| {
        let _session = crate::kernel::VerificationSession::enter();
        let (preservation, separation, old, goal) =
            tests::definedness_fixture(size, ProgramType::UInt8);
        let mut facts = crate::kernel::proof::PureFactStore::from_ordered(&[]);
        facts = facts.with_fact(separation);
        facts = facts.with_fact(old.clone());
        for i in 0..size {
            let Proposition::MemoryReadDefined {
                memory,
                pointer,
                value_type,
                ..
            } = &old
            else {
                unreachable!()
            };
            facts = facts.with_fact(Proposition::MemoryReadDefined {
                point: Default::default(),
                at: None,
                memory: memory.clone().store(
                    pointer.clone(),
                    crate::kernel::test_terms::int32_literal_value(i as u32),
                ),
                pointer: pointer.clone(),
                value_type: *value_type,
            });
            facts = facts.with_fact(Proposition::MemoryReadDefined {
                point: Default::default(),
                at: None,
                memory: memory.clone(),
                pointer: Address::symbolic(Variable(8_500_000 + i)),
                value_type: *value_type,
            });
        }
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            preservation.apply(|p| facts.contains(p))
        });
        assert_eq!(result.unwrap(), goal);
        work
    });
    assert!(costs.iter().all(|cost| *cost == costs[0]), "{costs:?}");
    assert!(costs[0] > 0);
}

#[test]
fn preservation_separation_orientations_use_exact_indexes() {
    for reversed in [false, true] {
        for present in [false, true] {
            let costs = [1, 4, 16].map(|size| {
                let _session = crate::kernel::VerificationSession::enter();
                let (preservation, goal) = tests::fixture(4, false);
                let Proposition::ResourceSeparate { left, right } = &preservation.separation else {
                    unreachable!()
                };
                let mut ambient = Vec::new();
                for index in 0..size {
                    let other = Resource::Memory(crate::kernel::test_terms::int32_literal_range(
                        Address::symbolic(Variable(8_900_000 + index)),
                        0,
                        1,
                    ));
                    // Grow both separations of this same footprint and
                    // unrelated separations. Neither may be scanned on a miss.
                    ambient.push(Proposition::ResourceSeparate {
                        left: left.clone(),
                        right: Box::new(other.clone()),
                    });
                    ambient.push(Proposition::ResourceSeparate {
                        left: Box::new(other),
                        right: right.clone(),
                    });
                }
                if present {
                    ambient.push(if reversed {
                        Proposition::ResourceSeparate {
                            left: right.clone(),
                            right: left.clone(),
                        }
                    } else {
                        preservation.separation.clone()
                    });
                }
                let facts = crate::kernel::proof::facts::PureFactStore::from_ordered(&ambient);
                let (result, cost) = crate::instrumentation::measure_deterministic_work(|| {
                    preservation.apply(|fact| facts.contains(fact))
                });
                if present {
                    assert_eq!(result.unwrap(), goal);
                } else {
                    assert_eq!(
                        result.unwrap_err(),
                        "preserve separation is not exactly available"
                    );
                }
                assert!(cost > 0);
                cost
            });
            assert!(
                costs.iter().all(|cost| *cost == costs[0]),
                "reversed={reversed}, present={present}: {costs:?}"
            );
        }
    }
}

#[test]
fn wide_resource_field_preservation_scales_with_explicit_steps_not_ambient_instances() {
    for format in [MachineIntegerType::Int64, MachineIntegerType::UInt64] {
        let mut baseline = None;
        for instances in [4, 16, 64, 256] {
            let _session = crate::kernel::VerificationSession::enter();
            let value = format.symbolic_value(Variable(8_390_901));
            let (preservation, goal) =
                tests::resource_fixture_with_values(instances, format, value.clone(), value);
            for steps in [1, 4, 16, 64] {
                let exports = KernelTermExport::machine_export_count();
                let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                    for _ in 0..steps {
                        assert_eq!(
                            preservation
                                .apply(|p| p == &preservation.separation)
                                .unwrap(),
                            goal
                        );
                    }
                });
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                let one = *baseline.get_or_insert(work);
                assert_eq!(
                    work,
                    one * steps,
                    "{format:?}: {instances} instances, {steps} steps"
                );
            }
        }
    }
}

#[test]
fn separated_access_index_keeps_the_widest_span_and_does_not_search_for_interior_cells() {
    let _session = crate::kernel::VerificationSession::enter();
    let state = ExecutionState::new().begin_function_entry_memory();
    let footprint = Resource::Footprint(crate::kernel::RegionFootprint::transition(
        "region(0).footprint".into(),
        &state,
        &state,
    ));
    let base = Address::symbolic(Variable(8_390_901));
    let span = |n: u32| {
        Resource::Memory(crate::kernel::test_terms::int32_literal_range(
            base.clone(),
            0,
            n,
        ))
    };
    let mut facts = PureFactContext::new();
    for n in (1..=128).rev() {
        facts = facts.assume_proposition(Proposition::ResourceSeparate {
            left: Box::new(span(n)),
            right: Box::new(footprint.clone()),
        });
    }
    assert_eq!(
        facts.separated_access(&footprint, base.clone()),
        Some(&span(128))
    );
    assert!(
        facts
            .separated_access(&footprint, base.offset_by_bytes(4))
            .is_none()
    );
}
