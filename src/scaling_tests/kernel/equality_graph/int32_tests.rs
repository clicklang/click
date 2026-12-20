// Scaling tests of `src/kernel/equality_graph/int32_tests.rs`: deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

use crate::kernel::test_terms::{folded_add, int32_value};

#[test]
fn word_xor_congruence_survives_reversed_operands_and_late_aliases() {
    for size in [4u64, 16, 64, 256] {
        let _session = VerificationSession::enter();
        let mut graph = EqualityGraph::default();
        let (a, b) = (var(0), var(1));
        let terms = |i| {
            let x = var(i + 2);
            (
                binary_root!(UInt32, BitwiseXor, a.clone(), x.clone()),
                binary_root!(UInt32, BitwiseXor, x, b.clone()),
            )
        };
        for i in 0..size {
            let (left, right) = terms(i);
            assert!(!graph.are_int32_equal(&left, &right));
        }
        let (((), work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                graph.add_int32_equality(&a, &b);
                for i in 0..size {
                    let (left, right) = terms(i);
                    assert!(graph.are_int32_equal(&left, &right));
                }
            })
        });
        assert!(work < 1000 * size as usize, "size={size}, work={work}");
        assert!(
            map_work < 10_000 * size as usize * (size.ilog2() as usize + 1),
            "size={size}, map work={map_work}"
        );
        assert!(!graph.are_int32_equal(
            &binary_root!(UInt32, Remainder, a, var(2)),
            &binary_root!(UInt32, Remainder, var(2), b),
        ));
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.3s in the parallel gate"]
fn unsigned_congruence_registration_and_late_merges_scale_with_touched_uses() {
    for size in [16u64, 64, 256, 1024] {
        let _session = VerificationSession::enter();
        let (((), work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                let mut graph = EqualityGraph::default();
                for i in 0..size {
                    let (a, b) = (var(i), var(i + size));
                    let (left, right) = (
                        unsigned_composition(a.clone()),
                        unsigned_composition(b.clone()),
                    );
                    assert!(!graph.are_int32_equal(&left, &right));
                    graph.add_int32_equality(&a, &b);
                    assert!(graph.are_int32_equal(&left, &right));
                }
            })
        });
        assert!(work < 1000 * size as usize, "size={size}, work={work}");
        assert!(
            map_work < 10_000 * size as usize * (size.ilog2() as usize + 1),
            "size={size}, map work={map_work}"
        );
    }
}

#[test]
fn fact_transport_graph_queries_scale_without_building_the_legacy_index() {
    for size in [16u64, 64, 256, 512] {
        let _session = VerificationSession::enter();
        let mut context = PureFactContext::new();
        for index in 0..size {
            context = context.assume_condition_field(eq(&var(index), &var(index + 1)), true);
        }
        let sum = |value| folded_add(value, int32_literal(1));
        let source = root_condition::signed_less_than(sum(var(0)), var(size + 2));
        let _scope = context.enter_id_scope();
        PureFactContext::reset_bitvector_equality_index_fact_visits();
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            for index in 1..=size {
                let target = root_condition::signed_less_than(sum(var(index)), var(size + 2));
                assert!(context.stored_condition_matches(&source, target.producer_view()));
            }
        });
        assert_eq!(PureFactContext::bitvector_equality_index_fact_visits(), 0);
        assert!(work < 200 * size as usize, "size={size}, work={work}");
    }
}

#[test]
fn resolved_four_byte_load_graph_queries_scale_without_fact_index() {
    for size in [16u64, 64, 256, 512] {
        let _session = VerificationSession::enter();
        let pointer = Address::new("resolved-int32-scale".into(), AddressOffset::constant(0));
        let sum = |value| folded_add(value, int32_literal(1));
        let memory = intern_memory(
            SymbolicMemory::new()
                .with_block("resolved-int32-scale", 4)
                .store(pointer.clone(), int32_value(sum(var(0)))),
        );
        let load = int32_var(load_variable_for_cell_with_origin(
            &crate::kernel::ProgramPoint::starting_at(memory.memory()),
            &pointer,
            crate::kernel::LoadKind::Int32,
            4,
            &crate::kernel::ProgramPoint::starting_at(memory.memory()),
        ));
        let mut context = PureFactContext::new();
        for index in 0..size {
            context = context.assume_condition_field(eq(&var(index), &var(index + 1)), true);
        }
        let _scope = context.enter_id_scope();
        PureFactContext::reset_bitvector_equality_index_fact_visits();
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            for index in 1..=size {
                assert!(context.memory_load_operands_proven_equal(
                    V::Shared(&load),
                    V::Shared(&sum(var(index)))
                ));
            }
        });
        assert_eq!(PureFactContext::bitvector_equality_index_fact_visits(), 0);
        assert!(work < 250 * size as usize, "size={size}, work={work}");
    }
}

#[test]
fn two_resolved_four_byte_load_queries_scale_without_fact_index() {
    for size in [16u64, 64, 256, 512] {
        let _session = VerificationSession::enter();
        let pointer = |offset| {
            Address::new(
                "two-resolved-int32-scale".into(),
                AddressOffset::constant(offset),
            )
        };
        let sum = |value| folded_add(value, int32_literal(1));
        let memory = intern_memory(
            SymbolicMemory::new()
                .with_block("two-resolved-int32-scale", 8)
                .store(pointer(0), int32_value(sum(var(0))))
                .store(pointer(4), int32_value(sum(var(size)))),
        );
        let load = |offset| {
            int32_var(load_variable_for_cell_with_origin(
                &crate::kernel::ProgramPoint::starting_at(memory.memory()),
                &pointer(offset),
                crate::kernel::LoadKind::Int32,
                4,
                &crate::kernel::ProgramPoint::starting_at(memory.memory()),
            ))
        };
        let (left, right) = (load(0), load(4));
        let mut context = PureFactContext::new();
        for index in 0..size {
            context = context.assume_condition_field(eq(&var(index), &var(index + 1)), true);
        }
        let _scope = context.enter_id_scope();
        PureFactContext::reset_bitvector_equality_index_fact_visits();
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..size {
                assert!(
                    context.memory_load_operands_proven_equal(V::Shared(&left), V::Shared(&right))
                );
            }
        });
        assert_eq!(PureFactContext::bitvector_equality_index_fact_visits(), 0);
        assert!(work < 250 * size as usize, "size={size}, work={work}");
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.5s in the parallel gate"]
fn direct_composite_int32_argument_graph_queries_scale_without_fact_index() {
    for size in [16u64, 64, 256, 512] {
        let _session = VerificationSession::enter();
        let sum = |value| folded_add(value, int32_literal(1));
        let resource = |value| Resource::Composite {
            name: "indexed-value-scale".into(),
            arguments: vec![int32_value(sum(value)).into()].into(),
        };
        let left = resource(var(0));
        let mut context = PureFactContext::new();
        for index in 0..size {
            context = context.assume_condition_field(eq(&var(index), &var(index + 1)), true);
        }
        let _scope = context.enter_id_scope();
        PureFactContext::reset_bitvector_equality_index_fact_visits();
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            for index in 1..=size {
                assert!(crate::kernel::memory_history::resources_directly_match(
                    &left,
                    &resource(var(index)),
                    &context,
                ));
            }
        });
        assert_eq!(PureFactContext::bitvector_equality_index_fact_visits(), 0);
        assert!(work < 250 * size as usize, "size={size}, work={work}");
    }
}

#[test]
fn resource_instance_int32_argument_graph_queries_scale_without_fact_index() {
    for size in [16u64, 64, 256, 512] {
        let _session = VerificationSession::enter();
        let schema = ResourceFieldSchema::new(vec![(
            "stamp".into(),
            ResourceFieldType::Program(ProgramType::Int32),
        )])
        .unwrap();
        let sum = |value| folded_add(value, int32_literal(1));
        let instance = |value| {
            Resource::Instance(
                ResourceInstance::new(
                    InstanceId::from_variable(Variable(6200)),
                    "instance-value-scale".into(),
                    vec![int32_value(sum(value)).into()].into(),
                    schema.clone(),
                    vec![crate::kernel::test_terms::int32_literal_value(3).into()].into(),
                )
                .unwrap(),
            )
        };
        let left = instance(var(0));
        let mut context = PureFactContext::new();
        for index in 0..size {
            context = context.assume_condition_field(eq(&var(index), &var(index + 1)), true);
        }
        let _scope = context.enter_id_scope();
        PureFactContext::reset_bitvector_equality_index_fact_visits();
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            for index in 1..=size {
                assert!(crate::kernel::memory_history::resources_directly_match(
                    &left,
                    &instance(var(index)),
                    &context,
                ));
            }
        });
        assert_eq!(PureFactContext::bitvector_equality_index_fact_visits(), 0);
        assert!(work < 300 * size as usize, "size={size}, work={work}");
    }
}

#[test]
fn typed_int32_value_graph_queries_scale_without_fact_index() {
    for size in [16u64, 64, 256, 512] {
        let _session = VerificationSession::enter();
        let sum = |value| folded_add(value, int32_literal(1));
        let left = int32_value(sum(var(0)));
        let mut context = PureFactContext::new();
        for index in 0..size {
            context = context.assume_condition_field(eq(&var(index), &var(index + 1)), true);
        }
        let _scope = context.enter_id_scope();
        PureFactContext::reset_bitvector_equality_index_fact_visits();
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            for index in 1..=size {
                let right = int32_value(sum(var(index)));
                assert!(crate::kernel::reasoning::memory_resolution::program_values_proven_equal_for_memory_resolution(
                    &left, &right, &context,
                ));
            }
        });
        assert_eq!(PureFactContext::bitvector_equality_index_fact_visits(), 0);
        assert!(work < 200 * size as usize, "size={size}, work={work}");
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.5s in the parallel gate"]
fn certified_int32_graph_queries_scale_without_fact_index() {
    for size in [16u64, 64, 256, 512] {
        let _session = VerificationSession::enter();
        let sum = |value| folded_add(value, int32_literal(1));
        let left = sum(var(0));
        let mut context = PureFactContext::new();
        for index in 0..size {
            context = context.assume_condition_field(eq(&var(index), &var(index + 1)), true);
        }
        let _scope = context.enter_id_scope();
        PureFactContext::reset_bitvector_equality_index_fact_visits();
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            for index in 1..=size {
                let goal = Proposition::condition_is(eq(&left, &sum(var(index))), true);
                assert!(crate::kernel::PureFactContext::settles_exactly(
                    &context, &goal,
                ));
            }
        });
        assert_eq!(PureFactContext::bitvector_equality_index_fact_visits(), 0);
        assert!(work < 300 * size as usize, "size={size}, work={work}");
    }
}

#[test]
fn graph_equal_addend_matching_scales_without_the_legacy_index() {
    for size in [16u64, 64, 256, 512] {
        let _session = VerificationSession::enter();
        let mut context = PureFactContext::new();
        for index in 0..size {
            context = context.assume_condition_field(eq(&var(index), &var(index + 1)), true);
        }
        let fixed = var(size + 2);
        let last = var(size + 3);
        let left = folded_add(folded_add(var(0), fixed.clone()), last.clone());
        let _scope = context.enter_id_scope();
        PureFactContext::reset_bitvector_equality_index_fact_visits();
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            for index in 1..=size {
                let right = folded_add(var(index), folded_add(fixed.clone(), last.clone()));
                assert!(add_terms_equal(&context, &left, &right));
            }
        });
        assert_eq!(PureFactContext::bitvector_equality_index_fact_visits(), 0);
        assert!(work < 200 * size as usize, "size={size}, work={work}");
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.7s in the parallel gate"]
fn int32_context_insertion_and_forks_scale_with_indexed_work() {
    for size in [16u64, 64, 256, 1024] {
        let _session = VerificationSession::enter();
        let ((context, work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                let mut context = PureFactContext::new();
                for i in 0..size {
                    context = context.assume_condition_field(eq(&var(i), &var(i + 1)), true);
                    assert!(context.equality_graph.are_int32_equal(&var(0), &var(i + 1)));
                }
                context
            })
        });
        let logarithm = size.ilog2() as usize + 1;
        assert!(work < 300 * size as usize, "size={size}, work={work}");
        assert!(
            map_work < 1200 * size as usize * logarithm,
            "size={size}, map work={map_work}"
        );
        let (((), work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                let branch = context
                    .clone()
                    .assume_condition_field(eq(&var(size), &var(size + 1)), true);
                assert!(
                    branch
                        .equality_graph
                        .are_int32_equal(&var(0), &var(size + 1))
                );
                assert!(
                    !context
                        .equality_graph
                        .are_int32_equal(&var(0), &var(size + 1))
                );
            })
        });
        assert!(work < 300, "size={size}, fork work={work}");
        assert!(
            map_work < 1200 * logarithm,
            "size={size}, fork map work={map_work}"
        );
    }
}

#[test]
fn scalar_support_tracking_does_not_compare_unrelated_state_contents_across_arenas() {
    fn sample(size: usize) -> (PureFactContext, usize) {
        std::thread::spawn(move || {
            let _session = VerificationSession::enter();
            let address = Address::new("selected".into(), AddressOffset::constant(0));
            let mut memory = SymbolicMemory::new().with_block("selected", 4);
            for i in 0..size {
                memory = memory.with_block(format!("unrelated-{i}"), 4);
            }
            let memory = intern_memory(memory.store(
                address.clone(),
                crate::kernel::test_terms::int32_literal_value(7),
            ));
            let load = read_word(
                ProgramPoint::at(&memory),
                Box::new(address),
                crate::kernel::LoadKind::Int32,
            );
            crate::instrumentation::measure_deterministic_work(|| {
                PureFactContext::new().assume_condition_field(eq(&load, &int32_literal(7)), true)
            })
        })
        .join()
        .expect("independent verification arena")
    }
    let work = [16, 64, 256, 1024].map(|size| {
        // Retain the first context while admitting the same raw load shape in
        // another arena. Global raw-term interning used to compare the two
        // complete, independently allocated states during the second insert.
        let (held, _) = sample(size);
        let (_, work) = sample(size);
        drop(held);
        work
    });
    assert!(
        work.iter()
            .all(|sample| sample.abs_diff(work[0]) <= 4 && *sample < 160),
        "second-arena work at sizes 16, 64, 256, 1024: {work:?}"
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn offset_premise_shallow_decision_and_forks_scale() {
    let add = |v| binary_root!(Int32, Add, v, int32_literal(1));
    for size in [16u64, 64, 256, 512] {
        let _session = VerificationSession::enter();
        let mut parent = PureFactContext::new();
        PureFactContext::reset_bitvector_equality_index_fact_visits();
        let (((), work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                for i in 0..size {
                    parent = parent.clone().assume_condition_field(
                        StoredConditionTerm::address_offset_equal(
                            &scale_int32_root(var(i), 4),
                            &scale_int32_root(var(i + 1), 4),
                        ),
                        true,
                    );
                }
                for i in 1..=size {
                    assert_eq!(
                        parent.decide_bitvector_equality_shallow_views(
                            V::Shared(&add(var(0))),
                            V::Shared(&add(var(i)))
                        ),
                        Some(true)
                    );
                    assert_eq!(
                        parent.decide_boolean_operand(eq(&var(0), &var(i)).producer_view()),
                        Some(true)
                    );
                }
                let branch = parent
                    .clone()
                    .assume_condition_field(eq(&var(size), &var(size + 1)), true);
                assert_eq!(
                    branch.decide_bitvector_equality_shallow_views(
                        V::Shared(&add(var(0))),
                        V::Shared(&add(var(size + 1)))
                    ),
                    Some(true)
                );
                assert_ne!(
                    parent.decide_bitvector_equality_shallow_views(
                        V::Shared(&add(var(0))),
                        V::Shared(&add(var(size + 1)))
                    ),
                    Some(true)
                );
            })
        });
        assert_eq!(PureFactContext::bitvector_equality_index_fact_visits(), 0);
        assert!(work < 150 * size as usize, "size={size}, work={work}");
        assert!(
            map_work < 1500 * size as usize * (size.ilog2() as usize + 1),
            "size={size}, map work={map_work}"
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.7s in the parallel gate"]
fn shared_constant_discovery_scales_with_the_admitted_chain() {
    for size in [16u64, 64, 256, 1024] {
        let _session = VerificationSession::enter();
        let mut context = PureFactContext::new();
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            for i in 0..size {
                context = context
                    .clone()
                    .assume_condition_field(eq(&var(i), &var(i + 1)), true);
            }
            context = context
                .clone()
                .assume_condition_field(eq(&var(size), &int32_literal(37)), true);
            assert_eq!(
                context.known_signed_constant_after_normalization_view(V::Shared(&var(0))),
                Some(37)
            );
        });
        assert!(work < 300 * size as usize, "size={size}, work={work}");
    }
}

#[test]
fn exact_alias_enumeration_ignores_unrelated_sources() {
    let mut previous = None;
    for size in [16u64, 64, 256] {
        let _session = VerificationSession::enter();
        let a = Address::symbolic(Variable(960_000));
        let b = Address::symbolic(Variable(960_001));
        let mut context = PureFactContext::new().assume_condition_field(
            StoredConditionTerm::address_equal(&a.clone(), &b.clone()),
            true,
        );
        for i in 0..size {
            context = context.assume_condition_field(
                StoredConditionTerm::address_equal(
                    &Address::symbolic(Variable(970_000 + 2 * i)),
                    &Address::symbolic(Variable(970_001 + 2 * i)),
                ),
                true,
            );
        }
        let (aliases, work) = crate::instrumentation::measure_deterministic_work(|| {
            context
                .exact_pointer_aliases(&a)
                .cloned()
                .collect::<Vec<_>>()
        });
        assert_eq!(aliases, vec![b]);
        if let Some(previous) = previous {
            assert_eq!(work, previous);
        }
        previous = Some(work);
    }
}

#[test]
fn string_literal_alias_lookup_ignores_other_aliases_of_the_pointer_and_unrelated_ones() {
    let mut previous = None;
    for size in [1u64, 8, 64] {
        let _session = VerificationSession::enter();
        let literal = |ordinal: u32, bytes: &[u8]| {
            let identity = crate::kernel::StringLiteralId::new("literal_alias_work", ordinal);
            crate::kernel::SymbolicMemory::string_literal_pointer(&identity, bytes)
        };
        let k = literal(0, b"k\0");
        let m = literal(1, b"M\0");
        let p = Address::symbolic(Variable(980_000));
        let missing = Address::symbolic(Variable(980_001));
        let mut context = PureFactContext::new();
        for i in 0..size {
            // Other pointers stated equal to `p`, and unrelated pairs.
            context = context
                .assume_condition_field(
                    StoredConditionTerm::address_equal(
                        &p.clone(),
                        &Address::symbolic(Variable(981_000 + i)),
                    ),
                    true,
                )
                .assume_condition_field(
                    StoredConditionTerm::address_equal(
                        &Address::symbolic(Variable(990_000 + 2 * i)),
                        &Address::symbolic(Variable(990_001 + 2 * i)),
                    ),
                    true,
                );
        }
        let filed = StoredConditionTerm::address_equal(&p.clone(), &k.clone());
        let (context, admission) = crate::instrumentation::measure_deterministic_work(move || {
            context.assume_condition_field(filed, true)
        });
        let ((hit, miss), query) = crate::instrumentation::measure_deterministic_work(|| {
            (
                context
                    .equality_graph
                    .unique_string_literal_alias(&p)
                    .cloned(),
                context
                    .equality_graph
                    .unique_string_literal_alias(&missing)
                    .cloned(),
            )
        });
        assert_eq!(hit, Some(k.clone()));
        assert_eq!(miss, None);
        // Filing the same literal again changes nothing; a second literal
        // leaves the pointer naming neither.
        let again = context.clone().assume_condition_field(
            StoredConditionTerm::address_equal(&k.clone(), &p.clone()),
            true,
        );
        assert_eq!(
            again.equality_graph.unique_string_literal_alias(&p),
            Some(&k)
        );
        let (ambiguous, refusal) = crate::instrumentation::measure_deterministic_work(|| {
            let context = context.clone().assume_condition_field(
                StoredConditionTerm::address_equal(&p.clone(), &m.clone()),
                true,
            );
            context
                .equality_graph
                .unique_string_literal_alias(&p)
                .cloned()
        });
        assert_eq!(ambiguous, None);
        let work = (admission, query, refusal);
        if let Some(previous) = previous {
            assert_eq!(work, previous, "size={size}");
        }
        previous = Some(work);
    }
}

#[test]
fn unrelated_wide_inputs_do_not_disable_selected_atomic_matching() {
    let mut baseline = None;
    for size in [16u64, 64, 256] {
        let _session = VerificationSession::enter();
        let mut context = PureFactContext::new()
            .assume_condition_field(eq(&var(980_000), &var(980_001)), true)
            .assume_condition_field(
                root_condition::signed_less_than(var(980_001), var(980_002)),
                true,
            );
        for i in 0..size {
            context = context.assume_condition_field(
                root_condition::uint64_equal(
                    crate::kernel::test_terms::uint64_var(Variable(i)),
                    crate::kernel::test_terms::uint64_var(Variable(i + 10_000)),
                ),
                true,
            );
        }
        let (found, work) = crate::instrumentation::measure_deterministic_work(|| {
            context.has_matching_stored_condition_fact_for_memory_resolution(
                &root_condition::signed_less_than(var(980_000), var(980_002)),
                true,
            )
        });
        assert!(found);
        if let Some(baseline) = baseline {
            assert_eq!(work, baseline, "size={size}");
        }
        baseline = Some(work);
    }
}

#[test]
fn unrelated_offset_inputs_preserve_the_selected_parameter_partition() {
    use crate::kernel::{ResourceContext, ResourceFact};
    let mut baseline = None;
    for size in [4u64, 16, 64, 256] {
        let _session = VerificationSession::enter();
        let parameter =
            |i| Address::new(AddressBase::ExternalArgument, scale_int32_root(var(i), 4));
        let write = parameter(990_000);
        let resources = ResourceContext::new().unchecked_with_fact(ResourceFact::own_memory(
            crate::kernel::test_terms::int32_literal_range(write.clone(), 0, 1),
        ));
        let mut context =
            PureFactContext::new().assume_proposition(Proposition::ResourceComposition(resources));
        for i in 0..size {
            context = context.assume_condition_field(
                StoredConditionTerm::address_offset_equal(
                    &scale_int32_root(var(i), 4),
                    &scale_int32_root(var(i + 10_000), 4),
                ),
                true,
            );
        }
        let (found, work) = crate::instrumentation::measure_deterministic_work(|| {
            context.parameter_store_partition(&write, 4).is_some()
        });
        assert!(found);
        if let Some(baseline) = baseline {
            assert_eq!(work, baseline, "size={size}");
        }
        baseline = Some(work);
        let relevant = context.assume_condition_field(eq(&var(990_000), &var(990_001)), true);
        assert!(relevant.parameter_store_partition(&write, 4).is_none());
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.8s in the parallel gate"]
fn complete_pointer_scalar_evidence_ignores_unrelated_inputs() {
    for size in [16u64, 64, 256, 1024] {
        let _session = VerificationSession::enter();
        let mut context = PureFactContext::new();
        for index in 0..size {
            context =
                context.assume_condition_field(eq(&var(index * 2), &var(index * 2 + 1)), true);
        }
        let pointer = |id| {
            Pointer::new(
                Address::new(AddressBase::ExternalArgument, scale_int32_root(var(id), 4)),
                ProgramType::Int32.ptr(),
            )
        };
        for (a, b) in [(941_010, 941_011), (941_011, 941_012)] {
            context = context.assume_condition_field(
                StoredConditionTerm::reduced_pointer_equal(&pointer(a), &pointer(b)),
                true,
            );
        }
        let (class, work) = crate::instrumentation::measure_deterministic_work(|| {
            context.recorded_equality_class_view(V::Shared(&var(941_010)))
        });
        let class: BTreeSet<Variable> = class
            .iter()
            .filter_map(|member| member.operand_view().variable().copied())
            .collect();
        assert_eq!(
            class,
            BTreeSet::from([Variable(941_011), Variable(941_012)])
        );
        assert!(work <= 32, "size={size}, work={work}");
    }
}

/// Unknown-class reads must not be paired with settled reads at other
/// states. With N reads in each group, one refused query used to allocate
/// N squared pairs and cost 95*N*N + 1 units (97,281 at N=32).
#[test]
fn constant_queries_ignore_other_state_candidates() {
    for same_address in [true, false] {
        let mut samples = Vec::new();
        for size in [4u64, 8, 16, 32] {
            let _session = VerificationSession::enter();
            let pointer = Address::new("constant-bridge-scale".into(), AddressOffset::constant(0));
            let query = var(880_000);
            let mut context = PureFactContext::new();
            let mut memory =
                SymbolicMemory::new().with_block("constant-bridge-scale", 4 * (size as u32 + 1));
            let mut unknown_reads = Vec::new();
            // Every state is separated by a call that may write the cell.
            // The postconditions can consistently equate the first N reads to
            // an unknown value and the later reads to different constants.
            for index in 0..2 * size {
                let mut address = pointer.clone();
                if !same_address && index >= size {
                    address.set_offset(AddressOffset::constant(4 * (index - size + 1) as i64));
                }
                memory = memory.with_call_memory_havoc(
                    Variable(881_000 + index),
                    &[crate::kernel::test_terms::int32_literal_range(
                        address.clone(),
                        0,
                        1,
                    )],
                    &PureFactContext::new(),
                    None,
                );
                let load = read_word(
                    ProgramPoint::at(&(intern_memory(memory.clone()))),
                    Box::new(address),
                    LoadKind::Int32,
                );
                if index < size {
                    context = context.assume_condition_field(eq(&load, &query), true);
                    unknown_reads.push(load);
                } else {
                    context = context.assume_condition_field(
                        eq(&load, &int32_literal((index - size + 1) as u32)),
                        true,
                    );
                }
            }
            let (answer, miss_work) = crate::instrumentation::measure_deterministic_work(|| {
                context.known_signed_constant_after_normalization_view(V::Shared(&query))
            });
            assert_eq!(answer, None, "havocs separate the states");
            // Distinct queries, not repeated hits in one query's memo.
            let ((), repeated_work) = crate::instrumentation::measure_deterministic_work(|| {
                for load in &unknown_reads {
                    assert_eq!(
                        context.known_signed_constant_after_normalization_view(V::Shared(load)),
                        None
                    );
                }
            });
            let explicit = context.assume_condition_field(eq(&query, &int32_literal(37)), true);
            let (answer, hit_work) = crate::instrumentation::measure_deterministic_work(|| {
                explicit.known_signed_constant_after_normalization_view(V::Shared(&query))
            });
            assert_eq!(
                answer,
                Some(37),
                "an explicit equality supplies the constant"
            );
            samples.push((size, miss_work, repeated_work, hit_work));
            assert!(miss_work <= 8 && hit_work <= 8, "{samples:?}");
            assert!(repeated_work <= 8 * size as usize, "{samples:?}");
        }
        eprintln!(
            "constant queries (same_address={same_address}; size, miss, repeated, hit): {samples:?}"
        );
    }
}

#[test]
fn unrelated_read_inputs_preserve_the_selected_parameter_partition() {
    use crate::kernel::{ResourceContext, ResourceFact};
    let mut samples = Vec::new();
    for size in [4u64, 16, 64, 256] {
        let _session = VerificationSession::enter();
        let write = Address::new(
            AddressBase::ExternalArgument,
            scale_int32_root(var(990_000), 4),
        );
        let resources = ResourceContext::new().unchecked_with_fact(ResourceFact::own_memory(
            crate::kernel::test_terms::int32_literal_range(write.clone(), 0, 1),
        ));
        let memory = intern_memory(SymbolicMemory::new());
        let mut context =
            PureFactContext::new().assume_proposition(Proposition::ResourceComposition(resources));
        for i in 0..size {
            let read = read_word(
                ProgramPoint::at(&memory),
                Box::new(Address::symbolic(Variable(920_000 + i))),
                LoadKind::Int32,
            );
            context = context.assume_condition_field(eq(&read, &var(930_000 + i)), true);
        }
        let (found, work) = crate::instrumentation::measure_deterministic_work(|| {
            context.parameter_store_partition(&write, 4).is_some()
        });
        samples.push((size, found, work));
        // The selected coordinate must still be rejected when a read equality
        // explicitly mentions it, even though unrelated reads are harmless.
        let read = read_word(
            ProgramPoint::at(&memory),
            Box::new(Address::symbolic(Variable(940_000))),
            LoadKind::Int32,
        );
        let relevant = context
            .clone()
            .assume_condition_field(eq(&read, &var(990_000)), true);
        assert!(relevant.parameter_store_partition(&write, 4).is_none());
        assert!(context.parameter_store_partition(&write, 4).is_some());
        assert!(
            context
                .equality_graph
                .offset_has_source_dependencies(&scale_int32_root(read, 4).clone())
        );
    }
    eprintln!("read-fact count, shortcut available, query work: {samples:?}");
    assert!(samples.iter().all(|(_, found, _)| *found), "{samples:?}");
    assert!(
        samples.iter().all(|(_, _, work)| *work == samples[0].2),
        "{samples:?}"
    );
}
