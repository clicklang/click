// Scaling tests of `src/kernel/equality_graph/fact_congruence_tests.rs`: deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.7s in the parallel gate"]
fn fact_lookup_does_not_scan_unrelated_facts() {
    let mut costs = Vec::new();
    for size in [8, 32, 128, 512] {
        let mut context = PureFactContext::new();
        for i in 0..size {
            context = context
                .assume_proposition(eq(call("f", vec![scalar(var(100 + i))]), var(10000 + i)));
        }
        context = context.assume_proposition(eq(var(100), var(50000)));
        let required = eq(call("f", vec![scalar(var(50000))]), var(10000));
        let (((), work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                assert!(context.contains_known(&required));
            })
        });
        costs.push((work, map_work));
    }
    eprintln!("fact lookup costs: {costs:?}");
    // Fourfold ambient growth adds only index height, not a fact scan.
    for pair in costs.windows(2) {
        assert!(pair[1].0 <= pair[0].0 * 2, "{costs:?}");
        assert!(pair[1].1 <= pair[0].1 * 2, "{costs:?}");
    }
}

#[test]
fn nested_application_registration_and_late_merge_scale_with_expression_size() {
    let mut costs = Vec::new();
    for size in [8usize, 32, 128, 512] {
        let nested = |mut value| {
            for _ in 0..size {
                value = call("nested", vec![scalar(value)]);
            }
            value
        };
        let a = nested(var(81));
        let b = nested(var(82));
        let (((), work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                let mut graph = EqualityGraph::default();
                assert!(!graph.are_int32_equal(&a, &b));
                graph.add_int32_equality(&var(81), &var(82));
                assert!(graph.are_int32_equal(&a, &b));
            })
        });
        costs.push((size, work, map_work));
    }
    for sample in &costs[1..] {
        let base = costs[0];
        assert!(sample.1 <= base.1 * (sample.0 / base.0) * 2, "{costs:?}");
        assert!(
            sample.2
                <= base.2 * (sample.0 / base.0) * (sample.0.ilog2() as usize + 1)
                    / (base.0.ilog2() as usize + 1)
                    * 2,
            "{costs:?}"
        );
    }
}

#[test]
fn signed_addition_definedness_lookup_scales_with_alias_delta() {
    let mut costs = Vec::new();
    for size in [32u64, 64, 128] {
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            let mut facts = PureFactContext::new().assume_condition_field(
                StoredConditionTerm::signed_add_overflows(var(61000), var(61001)),
                false,
            );
            for index in 0..size {
                facts = facts
                    .assume_proposition(eq(var(61000), var(62000 + index)))
                    .assume_condition_field(
                        StoredConditionTerm::signed_add_overflows(
                            var(63000 + index),
                            var(64000 + index),
                        ),
                        true,
                    );
                assert_eq!(
                    facts.decide_boolean_operand(
                        StoredConditionTerm::signed_add_overflows(var(62000 + index), var(61001))
                            .producer_view()
                    ),
                    Some(false)
                );
            }
        });
        costs.push(work);
    }
    assert!(costs[2] < 6 * costs[0], "{costs:?}");
}

#[test]
fn pointer_disequality_projection_ignores_unrelated_pointer_predicates() {
    let mut costs = Vec::new();
    for size in [16, 64, 256] {
        let mut facts = PureFactContext::new();
        for i in 0..size {
            facts = facts.assume_condition_field(
                StoredConditionTerm::address_equal(
                    &Address::symbolic(Variable(74000 + i)),
                    &Address::symbolic(Variable(75000 + i)),
                ),
                false,
            );
        }
        let (((), work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                let source = Address::symbolic(Variable(72999));
                facts = facts.assume_condition_field(
                    StoredConditionTerm::address_equal(
                        &source.clone(),
                        &coordinate_pointer("storage".into(), 73000),
                    ),
                    false,
                );
                facts = facts.assume_condition_field(
                    StoredConditionTerm::address_equal(
                        &source,
                        &coordinate_pointer("storage".into(), 73001),
                    ),
                    true,
                );
                assert!(facts.contains_known(&Proposition::condition_is(
                    StoredConditionTerm::address_offset_equal(
                        &AddressOffset::variable(Variable(73000)),
                        &AddressOffset::variable(Variable(73001))
                    ),
                    false
                )));
            })
        });
        costs.push((work, map_work));
    }
    for pair in costs.windows(2) {
        assert!(pair[1].0 <= pair[0].0 * 2, "{costs:?}");
        assert!(pair[1].1 <= pair[0].1 * 2, "{costs:?}");
    }
}

#[test]
fn pointer_comparison_evidence_work_ignores_unrelated_facts() {
    let mut costs = Vec::new();
    for size in [16, 64, 256] {
        let mut facts = PureFactContext::new();
        for i in 0..size {
            facts = facts.assume_condition_field(
                StoredConditionTerm::address_equal(
                    &coordinate_pointer(AddressBase::ExternalArgument, 79000 + i * 2),
                    &coordinate_pointer(AddressBase::ExternalArgument, 79001 + i * 2),
                ),
                false,
            );
        }
        let (((), work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                let left = coordinate_pointer(AddressBase::ExternalArgument, 78001);
                let right = coordinate_pointer(AddressBase::ExternalArgument, 78002);
                let alias = Address::symbolic(Variable(78003));
                // Registering the query before the premise must not choose a
                // canonical base that later loses the admitted comparison.
                let goal = Proposition::condition_is(
                    StoredConditionTerm::address_equal(&left.clone(), &alias.clone()),
                    false,
                );
                assert!(!facts.contains_known(&goal));
                facts = facts
                    .assume_condition_field(
                        StoredConditionTerm::address_equal(&left, &right.clone()),
                        false,
                    )
                    .assume_condition_field(
                        StoredConditionTerm::address_equal(&right, &alias),
                        true,
                    );
                assert!(facts.contains_known(&goal));
            })
        });
        costs.push((work, map_work));
    }
    for pair in costs.windows(2) {
        assert!(pair[1].0 <= pair[0].0 * 2, "{costs:?}");
        assert!(pair[1].1 <= pair[0].1 * 2, "{costs:?}");
    }
}

#[test]
fn full_pointer_alias_queries_do_not_walk_unrelated_conditions() {
    let mut costs = Vec::new();
    for size in [8_u64, 32, 128] {
        let (goal, premises) = selected_cursor_chain();
        let mut context = PureFactContext::new();
        for index in [2, 1, 4, 0, 3] {
            context = context.assume_proposition(premises[index].clone());
        }
        for index in 0..size {
            context = context.assume_condition_field(
                StoredConditionTerm::int32_equal(
                    OldMachineTerm::var(Variable(9_000_000 + index)),
                    OldMachineTerm::constant(index as u32),
                ),
                true,
            );
        }
        let Proposition::ConditionIs(condition, value) = goal else {
            unreachable!()
        };
        let (proved, work) = crate::instrumentation::measure_deterministic_work(|| {
            condition
                .pointer_equality()
                .expect("pointer goal")
                .with_written(|pair| context.equality_graph.knows_pointer_equation(pair, value))
        });
        assert!(proved);
        costs.push(work);
    }
    assert!(costs[0] > 0, "{costs:?}");
    assert!(costs[2] <= costs[0] + 32, "{costs:?}");
}

#[test]
fn cited_pointer_context_construction_scales_with_selected_conditions() {
    let mut costs = Vec::new();
    for size in [8_u64, 32, 128] {
        let (goal, mut selected) = selected_cursor_chain();
        for index in 0..size {
            selected.push(Proposition::condition_is(
                StoredConditionTerm::int32_equal(
                    OldMachineTerm::var(Variable(9_100_000 + index)),
                    OldMachineTerm::constant(index as u32),
                ),
                true,
            ));
        }
        let facts = crate::kernel::proof::PureFactStore::from_ordered(&selected);
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            crate::kernel::proof::fact_reasoning::normalize_using_conditions(
                &goal, &selected, &facts,
            )
        });
        result.expect("selected pointer context");
        costs.push(work);
    }
    for pair in costs.windows(2) {
        assert!(pair[1] <= pair[0] * 5 + 64, "{costs:?}");
    }
}

fn simplified_pointer_read_retention_work(count: u64, unrelated: u64) -> usize {
    let _session = VerificationSession::enter();
    let memory = intern_memory(SymbolicMemory::new());
    let mut context = PureFactContext::new();
    for index in 0..unrelated {
        context = context.assume_proposition(eq(var(90000 + index), var(91000 + index)));
    }
    let facts = (0..count)
        .map(|index| {
            let address = Address::symbolic(Variable(92000 + index));
            let read = Address::loaded_value(&memory, &address);
            let named = Address::symbolic(Variable(93000 + index));
            let value =
                Pointer::new(read.clone(), ProgramType::Int32Pointer).with_address(named.clone());
            let fact = crate::kernel::ExecutionPureFact::logical_read_equation(value, read.clone());
            (fact, named, read)
        })
        .collect::<Vec<_>>();
    let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
        for (fact, named, read) in &facts {
            fact.retain_pointer_read_definition(&context);
            assert!(context.pointers_known_equal(named, read));
        }
    });
    work
}

#[test]
fn simplified_pointer_read_retention_scales_with_selected_equations() {
    let samples = [8, 16, 32, 64].map(|count| simplified_pointer_read_retention_work(count, 64));
    assert!(samples[0] > 0);
    assert!(
        samples.windows(2).all(|pair| pair[1] <= 2 * pair[0] + 16),
        "{samples:?}"
    );
}

#[test]
fn simplified_pointer_read_retention_ignores_unrelated_facts() {
    let samples =
        [0, 16, 64, 256].map(|unrelated| simplified_pointer_read_retention_work(8, unrelated));
    assert!(samples[0] > 0);
    assert!(
        samples.iter().all(|work| *work == samples[0]),
        "{samples:?}"
    );
}

fn later_pointer_read_definition_work(count: u32, unrelated: u64) -> usize {
    let _session = VerificationSession::enter();
    let cell = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0));
    let other = Address::new(AddressBase::Heap(986_001), AddressOffset::constant(0));
    let mut memory = intern_memory(
        SymbolicMemory::new().store(other.clone(), ProgramValue::UInt32(0u32.into())),
    );
    let name = |memory: &SharedMemory, cell: &Address| {
        Address::loaded_value(
            &crate::kernel::memory_history::canonical_value_load_memory(memory, cell, 8),
            cell,
        )
    };
    let named = name(&memory, &cell);
    let context = PureFactContext::new();
    assert!(context.pointers_known_equal(&named, &Address::loaded_value(&memory, &cell)));
    for index in 0..unrelated {
        let address = Address::symbolic(Variable(986_100 + index));
        let _ = name(&memory, &address);
    }
    let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
        for index in 1..=count {
            memory = intern_memory(
                memory
                    .memory()
                    .clone()
                    .store(other.clone(), ProgramValue::UInt32(index.into())),
            );
            assert_eq!(named, name(&memory, &cell));
            assert!(context.pointers_known_equal(&named, &Address::loaded_value(&memory, &cell)));
        }
    });
    work
}

#[test]
fn later_pointer_read_definitions_scale_with_observations() {
    let samples = [8, 16, 32, 64].map(|count| later_pointer_read_definition_work(count, 0));
    assert!(samples[0] > 0);
    assert!(
        samples.windows(2).all(|pair| pair[1] <= 2 * pair[0] + 64),
        "{samples:?}"
    );
}

#[test]
fn later_pointer_read_definitions_ignore_unrelated_names() {
    let samples =
        [0, 16, 64, 256].map(|unrelated| later_pointer_read_definition_work(8, unrelated));
    assert!(samples[0] > 0);
    assert!(
        samples.iter().all(|work| *work == samples[0]),
        "{samples:?}"
    );
}

#[test]
fn complete_pointer_read_registration_scales_with_new_definitions() {
    fn work(steps: u64, unrelated: u64) -> usize {
        let _session = VerificationSession::enter();
        let mut facts = PureFactContext::new();
        for i in 0..unrelated {
            facts = facts.assume_condition_field(
                StoredConditionTerm::signed_less_than(
                    OldMachineTerm::var(Variable(988_100 + i)),
                    1000u32.into(),
                ),
                true,
            );
        }
        let slot = Address::symbolic(Variable(988_001));
        let mut value = Pointer::new(
            Address::symbolic(Variable(988_002)),
            ProgramType::Int32Pointer,
        );
        let mut memory = SymbolicMemory::new();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..steps {
                memory = memory
                    .clone()
                    .store(slot.clone(), ProgramValue::Pointer(value.clone()));
                let next = Pointer::new(
                    Address::loaded_value(&intern_memory_ref(&memory), &slot),
                    ProgramType::Int32Pointer,
                );
                assert!(facts.equality_graph.knows_condition(
                    &StoredConditionTerm::written_pointer_equal(&next.clone(), &value),
                    true
                ));
                value = next;
            }
        });
        work
    }
    let ambient = [0, 8, 16, 64].map(|n| work(4, n));
    assert!(ambient.iter().all(|w| *w <= ambient[0] + 32), "{ambient:?}");
    let chain = [2, 4, 8, 16].map(|n| work(n, 8));
    assert!(chain[0] > 0);
    assert!(chain.windows(2).all(|p| p[1] <= 3 * p[0]), "{chain:?}");
}

#[test]
fn pointer_domain_queries_scale_with_selected_read_definitions() {
    fn work(steps: u64, unrelated: u64) -> usize {
        let _session = VerificationSession::enter();
        let mut graph = EqualityGraph::default();
        for i in 0..unrelated {
            graph.add_equality(
                &Address::symbolic(Variable(991_000 + 2 * i)),
                &Address::symbolic(Variable(991_001 + 2 * i)),
            );
        }
        let slot = Address::symbolic(Variable(989_110));
        let target = Address::new(AddressBase::Heap(989_111), AddressOffset::constant(0));
        let mut previous = target.clone();
        let mut memory = SymbolicMemory::new();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..steps {
                memory = memory.clone().store(
                    slot.clone(),
                    ProgramValue::typed_pointer(previous.clone(), ProgramType::Int32Pointer),
                );
                let read = Address::loaded_value(&intern_memory_ref(&memory), &slot);
                assert!(graph.provenance_equal(&read, &target));
                assert!(graph.bounds_owner_is_root(&read));
                if previous != target {
                    assert!(graph.bounds_owners_equal(&read, &previous));
                }
                previous = read;
            }
        });
        work
    }
    let ambient = [0, 16, 64, 256].map(|n| work(4, n));
    assert!(
        ambient.iter().all(|work| *work <= ambient[0] + 32),
        "{ambient:?}"
    );
    let chain = [4, 8, 16, 32].map(|n| work(n, 16));
    assert!(chain[0] > 0);
    assert!(
        chain.windows(2).all(|pair| pair[1] <= 3 * pair[0]),
        "{chain:?}"
    );
}
