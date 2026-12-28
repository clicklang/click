use super::*;

#[test]
fn split_formation_selects_the_owned_piece_beside_unrelated_owners() {
    let mut samples = Vec::new();
    for size in [8u64, 32, 128] {
        let _session = crate::kernel::VerificationSession::enter();
        let (p, position, facts, mut resources, _) = split_formation_fixture();
        for i in 0..size {
            let other = Pointer::new(
                Address::new(
                    AddressBase::ExternalArgument,
                    crate::kernel::test_terms::int32_var_offset(Variable(932_000 + i), 4),
                ),
                ProgramType::Int32.ptr(),
            );
            resources = resources.unchecked_with_fact(ResourceFact::own_memory(
                MemoryRange::from_pointer_value(
                    &other,
                    &crate::kernel::test_terms::int32_literal(0),
                    &crate::kernel::test_terms::int32_literal(3),
                    4,
                ),
            ));
        }
        resources.admit_memory_input(&facts);
        let (allowed, work) = crate::instrumentation::measure_deterministic_work(|| {
            permits_at(&p, &position, &facts, &resources)
        });
        assert!(allowed);
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 64),
        "split formation searched unrelated owners: {samples:?}"
    );
}

#[test]
fn pointer_formation_uses_selected_bounds_beside_unrelated_ranges_and_facts() {
    let mut samples = Vec::new();
    for size in [4u64, 8, 16, 32] {
        let _session = crate::kernel::VerificationSession::enter();
        let p = pointer(931_000);
        let mut facts = PureFactContext::new();
        let mut resources =
            ResourceContext::new_with_equalities(&facts).unchecked_with_fact(view(&p, 0, 3));
        for i in 0..size {
            let other = pointer(932_000 + i);
            resources = resources.unchecked_with_fact(view(&other, 0, 3));
            facts = facts.assume_proposition(
                other
                    .opaque_coverage_fact(&MemoryRange::from_pointer_value(
                        &other,
                        &crate::kernel::test_terms::int32_literal(0),
                        &crate::kernel::test_terms::int32_literal(3),
                        4,
                    ))
                    .unwrap(),
            );
        }
        resources.admit_memory_input(&facts);
        let (allowed, work) = crate::instrumentation::measure_deterministic_work(|| {
            permits(&p, 12, &facts, &resources)
        });
        assert!(allowed);
        assert!(!permits(&p, 16, &facts, &resources));
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 64),
        "formation searched unrelated bounds: {samples:?}"
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.8s in the parallel gate"]
fn symbolic_offset_zero_query_does_not_build_unrelated_stated_keys() {
    let mut samples = Vec::new();
    for size in [16u64, 64, 256, 1024] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut facts = PureFactContext::new();
        for index in 0..size {
            facts = facts.assume_condition_field(
                crate::kernel::test_terms::root_condition::signed_less_than(
                    crate::kernel::test_terms::int32_var(Variable(934_000)),
                    crate::kernel::test_terms::int32_literal(10_000 + index as u32),
                ),
                true,
            );
        }
        let before = crate::persistent::persistent_node_allocations();
        let result = pointer_offset_by_elements_paths(
            &ExecutionState::new(),
            Pointer::new(Address::null(), ProgramType::Int32.ptr()),
            &crate::kernel::test_terms::int32_variable(934_001),
            4,
            false,
            false,
            ExecutionFacts::new(),
            Vec::new(),
            &facts,
        );
        let allocated = crate::persistent::persistent_node_allocations() - before;
        assert!(matches!(
            result.as_slice(),
            [ExpressionPath {
                outcome: ExpressionOutcome::UndefinedBehavior(UndefinedBehavior::PointerArithmetic),
                ..
            }]
        ));
        samples.push((size.ilog2() as usize + 1, allocated));
    }
    let (base_height, base_allocated) = samples[0];
    for (height, allocated) in samples {
        assert!(
            allocated <= base_allocated * height / base_height,
            "zero-offset query allocated {allocated} nodes (baseline {base_allocated})"
        );
    }
}

/// A slice parameter's entry facts, its span and its coverage, are read off
/// its own wide argument (`design/rust-slice-values.md`, step 3b): the
/// entry's work grows linearly with the slice parameters, and the first
/// slice's formation bounds stay one selected fact beside them.
#[test]
fn slice_entry_facts_grow_linearly_with_slice_parameters() {
    let sizes = [8u64, 32, 128];
    let mut samples = Vec::new();
    for size in sizes {
        let _session = crate::kernel::VerificationSession::enter();
        let slices = (0..size)
            .map(|index| {
                pointer(933_000 + index)
                    .with_element_count(crate::kernel::test_terms::uint64_literal(2))
            })
            .collect::<Vec<_>>();
        let function = program_function(
            ProgramType::Void,
            "many_slices",
            (0..size)
                .map(|index| {
                    program_parameter(format!("s{index}"), ProgramType::Int32.slice().ptr())
                })
                .collect(),
            program_skip(),
        );
        let arguments = slices
            .iter()
            .map(|slice| ProgramExpression::value(ProgramValue::Pointer(slice.clone())))
            .collect::<Vec<_>>();
        let (entry, work) = crate::instrumentation::measure_deterministic_work(|| {
            crate::kernel::program_function_contract_entry(
                &ExecutionState::new(),
                &function,
                &arguments,
            )
        });
        let entry = entry.unwrap();
        let context = entry
            .facts()
            .iter()
            .fold(PureFactContext::new(), |facts, fact| {
                facts.assume_proposition(fact.proposition().clone())
            });
        let first = slices[0].as_ptr();
        let resources = ResourceContext::new();
        assert!(permits(&first, 8, &context, &resources));
        assert!(!permits(&first, 12, &context, &resources));
        samples.push(work);
    }
    for (size, work) in sizes.iter().zip(&samples) {
        assert!(
            *work as u64 <= samples[0] as u64 * size / sizes[0] + 1_000,
            "slice entry work is not linear in its slice parameters: {samples:?}"
        );
    }
}

/// Coverage is found through the bounds class: pointers that only share the
/// address, each with coverage of its own bounds, add no candidates, and
/// neither do more pointers equal to the covered one.
#[test]
fn coverage_through_an_equal_pointer_ignores_aliases_of_the_address() {
    for related in [false, true] {
        let mut samples = Vec::new();
        for size in [8u64, 32, 128] {
            let _session = crate::kernel::VerificationSession::enter();
            let covered = pointer(935_000);
            let used =
                pointer(935_001).with_bounds_owner(Some(Address::symbolic(Variable(935_002))));
            let coverage = |value: &Pointer, end: u32| {
                value
                    .opaque_coverage_fact(&MemoryRange::from_pointer_value(
                        value,
                        &crate::kernel::test_terms::int32_literal(0),
                        &crate::kernel::test_terms::int32_literal(end),
                        4,
                    ))
                    .unwrap()
            };
            let equal = |other: &Pointer| {
                Proposition::condition_is(
                    StoredConditionTerm::written_pointer_equal(&covered.clone(), other),
                    true,
                )
            };
            let mut facts = PureFactContext::new()
                .assume_proposition(equal(&used))
                .assume_proposition(coverage(&covered, 3));
            for index in 0..size {
                let alias = pointer(936_000 + index);
                facts = if related {
                    facts.assume_proposition(equal(&alias))
                } else {
                    facts
                        .assume_proposition(Proposition::condition_is(
                            StoredConditionTerm::address_equal(
                                &covered.address().clone(),
                                &alias.address().clone(),
                            ),
                            true,
                        ))
                        .assume_proposition(coverage(&alias, 9))
                };
            }
            assert!(facts.opaque_pointer_covers(&used, used.address(), 12));
            let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
                assert!(facts.opaque_pointer_covers(&used, used.address(), 12));
                assert!(!facts.opaque_pointer_covers(&used, used.address(), 16));
            });
            samples.push(work);
        }
        assert!(
            samples.iter().all(|work| *work <= samples[0] + 64),
            "related {related}: coverage visited address aliases: {samples:?}"
        );
    }
}

/// Coverage stated of many pointers equal to the used one, or of many ranges
/// of one of them, is found by the range's place: a hit, a miss and the
/// closing equalities do not walk the related facts.
#[test]
fn coverage_of_equal_pointers_is_selected_by_place() {
    // Arguments, each with its own fact, before the equalities.
    check_coverage_is_selected_by_place(&[4, 16, 64], &[(true, true)], &[true], &[false]);
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: more sizes and shapes of the test above"]
fn coverage_of_equal_pointers_is_selected_by_place_in_every_shape() {
    let names = &[(true, false), (false, false), (true, true), (false, true)];
    let both = &[true, false];
    check_coverage_is_selected_by_place(&[4, 16, 64, 256], names, both, both);
}

fn check_coverage_is_selected_by_place(
    sizes: &[u64],
    names: &[(bool, bool)],
    constant_lengths: &[bool],
    equality_orders: &[bool],
) {
    use crate::kernel::test_terms::{int32_literal, int32_variable};
    for &(many_names, argument) in names {
        for &constant_length in constant_lengths {
            for &equalities_first in equality_orders {
                let mut builds = Vec::new();
                let mut lookups = Vec::new();
                for &size in sizes {
                    let _session = crate::kernel::VerificationSession::enter();
                    let used = named(argument, 938_000)
                        .with_bounds_owner(Some(Address::symbolic(Variable(938_001))));
                    let names = if many_names { size } else { 1 };
                    let name = |index: u64| named(argument, 939_000 + index % names);
                    let equalities = (0..names).map(|index| {
                        Proposition::condition_is(
                            StoredConditionTerm::written_pointer_equal(&used.clone(), &name(index)),
                            true,
                        )
                    });
                    let coverage = (0..size).map(|index| {
                        let end = if constant_length {
                            int32_literal(2 * index as u32 + 1)
                        } else {
                            int32_variable(940_000 + index)
                        };
                        name(index)
                            .opaque_coverage_fact(&MemoryRange::from_pointer_value(
                                &name(index),
                                &int32_literal(2 * index as u32),
                                &end,
                                4,
                            ))
                            .unwrap()
                    });
                    let mut order = equalities.collect::<Vec<_>>();
                    if equalities_first {
                        order.extend(coverage);
                    } else {
                        order.splice(0..0, coverage);
                    }
                    let (facts, build) = crate::instrumentation::measure_deterministic_work(|| {
                        order
                            .into_iter()
                            .fold(PureFactContext::new(), PureFactContext::assume_proposition)
                    });
                    builds.push(build);
                    let asked = [0, 2 * (size as u32 - 1), 1, 2 * size as u32 + 5].map(|at| {
                        let position = used.address().offset_by_bytes(at * 4);
                        let ask = || facts.opaque_pointer_covers(&used, &position, 4);
                        assert_eq!(ask(), constant_length && at % 2 == 0, "at {at}");
                        let ((_, steps), nodes) =
                            crate::persistent::measure_persistent_work(|| {
                                crate::instrumentation::measure_deterministic_work(ask)
                            });
                        (steps, nodes)
                    });
                    lookups.push(asked);
                }
                let shape = (many_names, argument, constant_length, equalities_first);
                for (size, (build, asked)) in sizes.iter().zip(builds.iter().zip(&lookups)) {
                    assert!(
                        *build as u64 * sizes[0] <= 2 * builds[0] as u64 * size,
                        "{shape:?}: admission is not near linear: {builds:?}"
                    );
                    // The smallest size has two levels.
                    let levels = size.ilog2() as usize;
                    for ((steps, nodes), (least, least_nodes)) in asked.iter().zip(&lookups[0]) {
                        assert!(
                            *steps <= least + 64 && *nodes <= least_nodes * levels / 2,
                            "{shape:?}: a lookup walked related coverage: {lookups:?}"
                        );
                    }
                }
            }
        }
    }
}
