use super::*;

#[test]
fn unsupported_admission_never_discovers_related_owners_or_aliases() {
    for aliases in [false, true] {
        let mut samples = Vec::new();
        for count in [4_u32, 16, 64, 256] {
            let pointer = |id| Address::symbolic(Variable(8_780_000 + u64::from(id)));
            let mut facts = PureFactContext::new();
            let mut resources = ResourceContext::new_with_equalities(&facts).unchecked_with_fact(
                ResourceFact::own_memory(crate::kernel::test_terms::int32_width_range(
                    pointer(0),
                    0,
                    4,
                    1,
                )),
            );
            for index in 1..count {
                if aliases {
                    facts = facts.assume_condition_field(
                        StoredConditionTerm::address_equal(&pointer(0), &pointer(index)),
                        true,
                    );
                } else {
                    resources = resources.unchecked_with_fact(ResourceFact::own_memory(
                        crate::kernel::test_terms::int32_width_range(
                            pointer(0),
                            index * 16,
                            index * 16 + 4,
                            1,
                        ),
                    ));
                }
            }
            resources.admit_memory_input(&facts);
            let output = ResourceFact::own_memory(crate::kernel::test_terms::int32_width_range(
                pointer(0),
                1,
                crate::kernel::test_terms::int32_var(Variable(8_790_000)),
                1,
            ));
            let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
                let mut goals = Vec::new();
                let conflict = resources
                    .check_return_boundary(std::slice::from_ref(&output), &facts, Some(&mut goals))
                    .unwrap();
                assert!(conflict.is_none());
                assert_eq!(goals.len(), 1);
                resources.clone().admit_without_discovery([output], &facts)
            });
            assert!(matches!(result, OwnershipAdmission::Unsupported(_)));
            samples.push(work);
            assert_eq!(
                resources.facts().len(),
                if aliases { 1 } else { count as usize }
            );
        }
        assert!(
            samples.iter().all(|work| *work <= samples[0] + 32),
            "aliases={aliases}: {samples:?}"
        );
    }
}

#[test]
fn first_ownership_queries_use_produced_indexes_and_direct_symbolic_bounds() {
    use crate::kernel::test_terms as t;
    for symbolic in [false, true] {
        for bounded in [false, true] {
            let mut samples = Vec::new();
            for count in [4_u32, 16, 64] {
                let _session = crate::kernel::VerificationSession::enter();
                let p = Address::new(
                    AddressBase::ExternalArgument,
                    AddressOffset::variable(Variable(8_795_000)),
                );
                let endpoint = t::int32_variable(8_795_001);
                let mut facts = PureFactContext::new();
                if bounded {
                    facts = facts
                        .assume_condition_field(
                            t::root_condition::signed_less_equal(
                                t::int32_literal(1),
                                endpoint.clone(),
                            ),
                            true,
                        )
                        .assume_condition_field(
                            t::root_condition::signed_less_equal(
                                endpoint.clone(),
                                t::int32_literal(4),
                            ),
                            true,
                        );
                }
                let mut parent = ResourceContext::new();
                for index in 0..count {
                    parent = parent.unchecked_with_fact(ResourceFact::own_memory(
                        t::int32_width_range(p.clone(), index * 8 + 16, index * 8 + 20, 1),
                    ));
                    // More direct bounds on the same selected term must not
                    // become a query-time traversal of its incident facts.
                    if bounded {
                        facts = facts.assume_condition_field(
                            t::root_condition::signed_less_equal(
                                endpoint.clone(),
                                t::int32_literal(index + 100),
                            ),
                            true,
                        );
                    }
                }
                let query = ResourceFact::own_memory(t::int32_width_range(
                    p,
                    0,
                    if symbolic {
                        endpoint
                    } else {
                        t::int32_literal(4)
                    },
                    1,
                ));
                let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                    let _fast = crate::kernel::search::FastOperationScope::enter(
                        "cold bounded ownership admission",
                    );
                    let result = parent.clone().admit_without_discovery([query], &facts);
                    assert_eq!(
                        matches!(result, OwnershipAdmission::Admitted { .. }),
                        !symbolic || bounded
                    );
                });
                samples.push(work);
            }
            assert!(
                samples.iter().all(|work| *work <= samples[0] + 64),
                "symbolic={symbolic}, bounded={bounded}: {samples:?}"
            );
        }
    }
}

#[test]
fn certified_group_and_loop_exchange_keep_fixed_memory_boundaries_as_aliases_grow() {
    for aliases in [false, true] {
        let mut group_samples = Vec::new();
        let mut loop_samples = Vec::new();
        for count in [4_u32, 16, 64] {
            let _session = crate::kernel::VerificationSession::enter();
            let base = Address::symbolic(Variable(8_797_000));
            let owner = |start: u32, end: u32| {
                ResourceFact::own_memory(crate::kernel::test_terms::int32_width_range(
                    base.clone(),
                    start,
                    end,
                    1,
                ))
            };
            let mut assumptions = PureFactContext::new();
            let before = owner(0, 4);
            let body = ResourceContext::new_with_equalities(&assumptions)
                .unchecked_with_fact(before.clone());
            let mut frame = body.fork_with_equalities(&assumptions);
            for index in 0..count {
                if aliases {
                    assumptions = assumptions.assume_condition_field(
                        StoredConditionTerm::address_equal(
                            &base.clone(),
                            &Address::symbolic(Variable(8_798_000 + u64::from(index))),
                        ),
                        true,
                    );
                } else {
                    frame = frame.unchecked_with_fact(owner(32 + 8 * index, 36 + 8 * index));
                }
            }
            frame.admit_memory_input(&assumptions);
            let exit = body
                .clone()
                .without_exact_representation(&before)
                .unwrap()
                .unchecked_with_facts([owner(0, 2), owner(2, 4)]);
            let sources = [owner(0, 2), owner(2, 4)]
                .map(|fact| exit.unique_owned_occurrence_for_fact(&fact).unwrap().0);
            let (restored, work) = crate::instrumentation::measure_deterministic_work(|| {
                exit.restore_frame_after_exchange(&body, &frame, &Default::default(), &assumptions)
                    .unwrap()
            });
            for (fact, source) in [owner(0, 2), owner(2, 4)].into_iter().zip(sources) {
                assert_eq!(restored.owned_fact_for_occurrence(source), Some(&fact));
            }
            loop_samples.push(work);
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                let added = frame
                    .clone()
                    .try_compose_certified_group_into_valid_context_delaying_normalization(
                        [owner(4, 6), owner(6, 8)],
                        &assumptions,
                    )
                    .unwrap();
                assert!(added.contains_exact_representation(&owner(4, 6)));
                let outputs = ResourceContext::new_with_equalities(&assumptions)
                    .unchecked_with_facts([owner(4, 6), owner(6, 8)]);
                let joined = frame
                    .clone()
                    .compose_checked_outputs(&outputs, &assumptions)
                    .unwrap();
                assert!(joined.contains_exact_representation(&owner(6, 8)));
                assert!(
                    frame
                        .clone()
                        .try_compose_certified_group_into_valid_context_delaying_normalization(
                            [owner(3, 5)],
                            &assumptions
                        )
                        .is_err()
                );
            });
            group_samples.push(work);
        }
        eprintln!(
            "certified boundary aliases={aliases}: {group_samples:?}; loop exchange: {loop_samples:?}"
        );
        for samples in [group_samples, loop_samples] {
            assert!(
                samples.iter().all(|work| *work <= samples[0] + 32),
                "{aliases}: {samples:?}"
            );
        }
    }
}

#[test]
fn symbolic_boundaries_are_bounded_as_owners_aliases_and_explicit_frames_grow() {
    use crate::kernel::test_terms as t;
    for axis in [
        "owners",
        "aliases",
        "same-block aliases",
        "explicit frame",
        "views after removal",
    ] {
        let mut samples = Vec::new();
        for count in [4_u64, 16, 64] {
            let _session = crate::kernel::VerificationSession::enter();
            let base = if axis == "views after removal" {
                Address::new(
                    AddressBase::ExternalArgument,
                    AddressOffset::variable(Variable(8_798_100)),
                )
            } else {
                Address::symbolic(Variable(8_798_100))
            };
            let n = t::int32_variable(8_798_101);
            let m = t::int32_variable(8_798_102);
            let span = |start, end| {
                ResourceFact::own_memory(t::int32_width_range(base.clone(), start, end, 1))
            };
            let mut facts = PureFactContext::new()
                .assume_condition_field(
                    t::root_condition::signed_less_equal(t::int32_literal(1), n.clone()),
                    true,
                )
                .assume_condition_field(
                    t::root_condition::signed_less_equal(n.clone(), t::int32_literal(8)),
                    true,
                );
            let held = span(t::int32_literal(0), n.clone());
            let output = span(
                n.clone(),
                if axis == "explicit frame" {
                    m.clone()
                } else {
                    t::int32_literal(16)
                },
            );
            let mut owners = vec![held];
            if axis == "explicit frame" {
                owners.push(span(m, t::int32_literal(24)));
            }
            for index in 0..count {
                match axis {
                    "aliases" | "same-block aliases" => {
                        let other = if axis == "aliases" {
                            Address::symbolic(Variable(8_799_000 + index))
                        } else {
                            base.with_offset(AddressOffset::variable(Variable(8_799_000 + index)))
                        };
                        facts = facts.assume_condition_field(
                            StoredConditionTerm::address_equal(&base.clone(), &other),
                            true,
                        );
                    }
                    _ => owners.push(span(
                        t::int32_literal(32 + 2 * index as u32),
                        t::int32_literal(33 + 2 * index as u32),
                    )),
                }
            }
            let mut frame = ResourceContext::new_with_equalities(&facts);
            if axis == "views after removal" {
                let old = ResourceFact::own_memory(t::int32_width_range(
                    Address::new(
                        AddressBase::ExternalArgument,
                        AddressOffset::variable(Variable(8_798_103)),
                    ),
                    0,
                    1,
                    1,
                ));
                frame = frame.unchecked_with_fact(old.clone());
                frame.admit_memory_input(&facts);
                frame = frame.without_exact_representation(&old).unwrap();
                for view in 0..count {
                    frame =
                        frame.unchecked_with_fact(ResourceFact::view_memory(t::int32_width_range(
                            Address::new(
                                AddressBase::ExternalArgument,
                                AddressOffset::variable(Variable(8_798_200 + view)),
                            ),
                            0,
                            1,
                            1,
                        )));
                }
            }
            frame = frame.unchecked_with_facts(owners.clone());
            frame.admit_memory_input(&facts);
            if axis == "explicit frame" {
                let conjunction = owners.iter().rev().fold(Resource::Emp, |rest, fact| {
                    Resource::star(rest, fact.resource().clone())
                });
                facts = facts.assume_proposition(Proposition::ResourceSeparate {
                    left: Box::new(output.resource().clone()),
                    right: Box::new(conjunction),
                });
                // Index maintenance belongs to explicit proof admission. The
                // query below only selects its retained source by exact root.
                frame.admit_memory_input(&facts);
            }
            let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
                let _fast = crate::kernel::search::FastOperationScope::enter(
                    "symbolic ownership boundary scaling",
                );
                frame
                    .clone()
                    .try_compose_checked_ownership_and_occurrences([output.clone()], &facts)
            });
            assert!(result.is_ok(), "{axis}/{count}: {result:?}");
            samples.push(work);
        }
        eprintln!("symbolic boundary {axis}: {samples:?}");
        assert!(
            samples.iter().all(|work| *work <= samples[0] + 48),
            "{axis}: {samples:?}"
        );
    }
}

#[test]
fn symbolic_outputs_against_private_scalar_frames_do_not_visit_the_slots() {
    let mut samples = Vec::new();
    for count in [4_usize, 16, 64] {
        let _session = crate::kernel::VerificationSession::enter();
        crate::kernel::set_never_address_taken_locals(
            (0..count)
                .map(|i| format!("boundary_hidden_{i}").into())
                .collect(),
        );
        let facts = PureFactContext::new();
        let frame = ResourceContext::new().unchecked_with_facts((0..count).map(|i| {
            ResourceFact::own_memory(crate::kernel::test_terms::int32_literal_range(
                crate::kernel::SymbolicMemory::local_pointer(format!("boundary_hidden_{i}")),
                0,
                4,
            ))
        }));
        let output = ResourceFact::own_memory(crate::kernel::test_terms::int32_width_range(
            Address::symbolic(Variable(8_798_901)),
            0,
            crate::kernel::test_terms::int32_var(Variable(8_798_902)),
            4,
        ));
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            let _fast =
                crate::kernel::search::FastOperationScope::enter("private frame coverage scaling");
            frame.clone().admit_without_discovery([output], &facts)
        });
        assert!(matches!(result, OwnershipAdmission::Admitted { .. }));
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 32),
        "private frame: {samples:?}"
    );
}

#[test]
fn entry_argument_and_automatic_storage_boundaries_do_not_visit_owner_blocks() {
    for query_is_local in [false, true] {
        let mut samples = Vec::new();
        for count in [4_u32, 16, 64] {
            let _session = crate::kernel::VerificationSession::enter();
            let facts = PureFactContext::new();
            let range = |block, offset| {
                ResourceFact::own_memory(crate::kernel::test_terms::int32_literal_range(
                    Address::new(block, AddressOffset::constant(offset)),
                    0,
                    4,
                ))
            };
            let frame = ResourceContext::new().unchecked_with_facts((0..count).map(|i| {
                if query_is_local {
                    range(AddressBase::ExternalArgument, i64::from(i) * 8)
                } else {
                    range(AddressBase::Concrete(format!("local:boundary_{i}")), 0)
                }
            }));
            let output = if query_is_local {
                range(AddressBase::Concrete("local:output".into()), 0)
            } else {
                range(AddressBase::ExternalArgument, 0)
            };
            let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
                let _fast = crate::kernel::search::FastOperationScope::enter(
                    "allocation-class boundary scaling",
                );
                frame.checked_frontier_boundary_conflict(&[output], &facts)
            });
            assert!(matches!(result, Ok(None)));
            samples.push(work);
        }
        assert!(
            samples.iter().all(|work| *work == samples[0]),
            "{query_is_local}: {samples:?}"
        );
    }
}

#[test]
fn selected_unfold_frame_restoration_does_not_visit_unrelated_owners() {
    let mut samples = Vec::new();
    for count in [4_u64, 16, 64] {
        let _session = crate::kernel::VerificationSession::enter();
        let facts = PureFactContext::new();
        let instance = ResourceInstance::new(
            InstanceId::from_variable(Variable(8_798_950)),
            "framed_body".into(),
            vec![].into(),
            ResourceFieldSchema::new(vec![(
                "tag".into(),
                ResourceFieldType::Program(ProgramType::Int32),
            )])
            .unwrap(),
            vec![crate::kernel::test_terms::int32_literal_value(7).into()].into(),
        )
        .unwrap();
        let owner = |id| {
            ResourceFact::own_memory(crate::kernel::test_terms::int32_literal_range(
                Address::symbolic(Variable(id)),
                0,
                4,
            ))
        };
        let child = owner(8_798_951);
        let body = ResourceContext::new()
            .unchecked_with_fact(ResourceFact::own(Resource::Instance(instance.clone())));
        let frame = body
            .clone()
            .unchecked_with_facts((0..count).map(|i| owner(8_799_000 + i)));
        let exit = body
            .clone()
            .unfold_instance_body(&instance, [child.clone()], &facts)
            .unwrap()
            .unwrap();
        let occurrence = exit.unique_owned_occurrence_for_fact(&child).unwrap().0;
        let (restored, work) = crate::instrumentation::measure_deterministic_work(|| {
            let _fast = crate::kernel::search::FastOperationScope::enter(
                "selected unfold loop-frame restoration",
            );
            exit.restore_frame_after_exchange(&body, &frame, &Default::default(), &facts)
                .unwrap()
        });
        assert_eq!(restored.owned_fact_for_occurrence(occurrence), Some(&child));
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 48),
        "selected unfold frame: {samples:?}"
    );
}

#[test]
fn a_lent_view_leaves_no_loop_and_is_told_without_a_scan() {
    use crate::kernel::test_terms::int32_literal_range;
    let base = |id| Address::symbolic(Variable(id));
    let view = ResourceFact::view_memory(int32_literal_range(base(8_798_970), 0, 1));
    for marked in [false, true] {
        let mut samples = Vec::new();
        for count in [4_u64, 16, 64, 256] {
            let _session = crate::kernel::VerificationSession::enter();
            let facts = PureFactContext::new();
            let views = |from| {
                (0..count).map(move |i| {
                    ResourceFact::view_memory(int32_literal_range(base(from + i), 0, 4))
                })
            };
            let body = ResourceContext::new().unchecked_with_facts(views(8_799_000));
            let frame =
                ResourceContext::new().unchecked_with_facts((0..count).map(|i| {
                    ResourceFact::own_memory(int32_literal_range(base(8_799_000 + i), 0, 4))
                }));
            let exit = body.clone().unchecked_with_fact(view.clone());
            // The body marked others of its views as some owned resource's.
            let mut state = crate::kernel::ExecutionState::new();
            state.record_opened_resource_views(
                views(8_799_000).flat_map(|view| exit.occurrences_for_fact(&view)),
            );
            if marked {
                state.record_opened_resource_views(exit.occurrences_for_fact(&view));
            }
            let (restored, work) = crate::instrumentation::measure_deterministic_work(|| {
                let _fast = crate::kernel::search::FastOperationScope::enter("lent view loop exit");
                exit.restore_frame_after_exchange(
                    &body,
                    &frame,
                    &state.opened_resource_views,
                    &facts,
                )
                .unwrap()
            });
            assert_eq!(restored.contains_exact_representation(&view), marked);
            assert_eq!(restored.fact_count() as u64, count + u64::from(marked));
            samples.push(work);
        }
        eprintln!("lent view, marked={marked}: {samples:?}");
        assert!(
            samples.windows(2).all(|pair| pair[1] <= pair[0] + 32),
            "lent view, marked={marked}: {samples:?}"
        );
    }
}

#[test]
fn divided_range_frame_restoration_does_not_visit_unrelated_owners() {
    use crate::kernel::test_terms::int32_literal_range;
    // A held owner at an unrelated symbolic address is not apart from `p` by
    // geometry, so the pieces are placed by what the body owned.
    for symbolic in [false, true] {
        let mut samples = Vec::new();
        for count in [4_u64, 16, 64, 256] {
            let _session = crate::kernel::VerificationSession::enter();
            let facts = PureFactContext::new();
            let base = |id| Address::symbolic(Variable(id));
            let part = |start, end| {
                ResourceFact::own_memory(int32_literal_range(base(8_798_960), start, end))
            };
            // The body owns `[0..4]` of the frame's `[0..6]` and leaves it divided.
            let body = ResourceContext::new_with_equalities(&facts).unchecked_with_fact(part(0, 4));
            body.admit_memory_input(&facts);
            let frame = ResourceContext::new_with_equalities(&facts)
                .unchecked_with_fact(part(0, 6))
                .unchecked_with_facts((0..count).map(|i| {
                    ResourceFact::own_memory(if symbolic {
                        int32_literal_range(base(8_799_100 + i), 0, 4)
                    } else {
                        let start = 32 + 8 * u32::try_from(i).unwrap();
                        int32_literal_range(base(8_798_960), start, start + 4)
                    })
                }));
            frame.admit_memory_input(&facts);
            let exit = body
                .clone()
                .without_exact_representation(&part(0, 4))
                .unwrap()
                .unchecked_with_facts([part(0, 1), part(1, 3), part(3, 4)]);
            let (restored, work) = crate::instrumentation::measure_deterministic_work(|| {
                let _fast = crate::kernel::search::FastOperationScope::enter(
                    "divided range loop-frame restoration",
                );
                exit.restore_frame_after_exchange(&body, &frame, &Default::default(), &facts)
                    .unwrap()
            });
            for held in [part(0, 1), part(1, 3), part(3, 4), part(4, 6)] {
                assert!(restored.contains_exact_representation(&held), "{held:?}");
            }
            assert!(!restored.contains_exact_representation(&part(0, 6)));
            samples.push(work);
        }
        eprintln!("divided range frame, symbolic={symbolic}: {samples:?}");
        // Four times the owners costs one more level of the ordered indexes.
        assert!(
            samples.windows(2).all(|pair| pair[1] <= pair[0] + 32),
            "divided range frame, symbolic={symbolic}: {samples:?}"
        );
    }
}

#[test]
fn divided_range_frame_restoration_grows_with_the_pieces_alone() {
    use crate::kernel::test_terms::int32_literal_range;
    // The pieces of the declared range are the exchange itself: the frame may
    // hold it in many, and the body may leave it in many.
    for (pieces_in_frame, pieces_at_exit) in [(true, false), (false, true), (true, true)] {
        let mut samples = Vec::new();
        for count in [8_u32, 32, 128, 512] {
            let _session = crate::kernel::VerificationSession::enter();
            let facts = PureFactContext::new();
            let part = |start, end| {
                let base = Address::symbolic(Variable(8_798_961));
                ResourceFact::own_memory(int32_literal_range(base, start, end))
            };
            let pieces = |divided: bool| -> Vec<_> {
                if divided {
                    (0..count).map(|i| part(i, i + 1)).collect()
                } else {
                    vec![part(0, count)]
                }
            };
            let body =
                ResourceContext::new_with_equalities(&facts).unchecked_with_fact(part(0, count));
            body.admit_memory_input(&facts);
            let frame = ResourceContext::new_with_equalities(&facts)
                .unchecked_with_facts(pieces(pieces_in_frame));
            frame.admit_memory_input(&facts);
            // The last element is given away, so the exchange is never empty.
            let mut left = pieces(pieces_at_exit);
            left.pop();
            if !pieces_at_exit {
                left.push(part(0, count - 1));
            }
            let exit = body
                .clone()
                .without_exact_representation(&part(0, count))
                .unwrap()
                .unchecked_with_facts(left.clone());
            let (restored, work) = crate::instrumentation::measure_deterministic_work(|| {
                let _fast = crate::kernel::search::FastOperationScope::enter(
                    "many-piece loop-frame restoration",
                );
                exit.restore_frame_after_exchange(&body, &frame, &Default::default(), &facts)
                    .unwrap()
            });
            for held in &left {
                assert!(restored.contains_exact_representation(held), "{held:?}");
            }
            assert_eq!(restored.fact_count(), left.len());
            samples.push(work);
        }
        eprintln!("pieces in frame={pieces_in_frame}, at exit={pieces_at_exit}: {samples:?}");
        // Four times the pieces is four times the work, and one more level of
        // the ordered indexes for each.
        assert!(
            samples.windows(2).all(|pair| pair[1] <= 6 * pair[0] + 32),
            "pieces in frame={pieces_in_frame}, at exit={pieces_at_exit}: {samples:?}"
        );
    }
}

#[test]
fn symbolic_endpoint_refusal_does_not_follow_a_growing_order_chain() {
    use crate::kernel::test_terms as t;
    let mut samples = Vec::new();
    for count in [4u64, 16, 64] {
        let _session = crate::kernel::VerificationSession::enter();
        let variable = |index| t::int32_variable(8_919_000 + index);
        let mut facts = PureFactContext::new();
        for index in 0..count {
            facts = facts.assume_condition_field(
                t::root_condition::signed_less_equal(variable(index), variable(index + 1)),
                true,
            );
        }
        let held = ResourceFact::own_memory(t::int32_width_range(
            Address::symbolic(Variable(8_919_100)),
            0,
            variable(0),
            1,
        ));
        let query = ResourceFact::own_memory(t::int32_width_range(
            Address::symbolic(Variable(8_919_100)),
            variable(count),
            100,
            1,
        ));
        let context = ResourceContext::new_with_equalities(&facts).unchecked_with_fact(held);
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            let _fast =
                crate::kernel::search::FastOperationScope::enter("bounded endpoint chain refusal");
            assert!(matches!(
                context.clone().admit_without_discovery([query], &facts),
                OwnershipAdmission::Unsupported(_)
            ));
        });
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 32),
        "{samples:?}"
    );
}

#[test]
fn cold_automatic_return_boundaries_do_not_visit_other_allocations() {
    for overlap in [false, true] {
        let mut samples = Vec::new();
        for count in [4u32, 16, 64] {
            let _session = crate::kernel::VerificationSession::enter();
            let local = |index| {
                Address::new(
                    AddressBase::Concrete(format!("local:bounded_return_{index}")),
                    AddressOffset::constant(0),
                )
            };
            let owner = |base, start: u32, end: u32| {
                ResourceFact::own_memory(crate::kernel::test_terms::int32_width_range(
                    base, start, end, 1,
                ))
            };
            let mut facts = PureFactContext::new();
            for index in 0..count {
                facts = facts.assume_condition_field(
                    StoredConditionTerm::address_equal(
                        &local(0),
                        &Address::symbolic(Variable(8_920_000 + u64::from(index))),
                    ),
                    true,
                );
            }
            let mut frame = ResourceContext::new();
            for index in 0..count {
                frame = frame.unchecked_with_fact(owner(local(index), 0, 4));
            }
            let output = owner(local(if overlap { 0 } else { count }), 0, 4);
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                let _fast =
                    crate::kernel::search::FastOperationScope::enter("cold automatic return delta");
                let result = frame.admit_returned_frontier(&[output], &facts);
                assert_eq!(
                    matches!(result, FlatBodyAdmission::Conflict { .. }),
                    overlap
                );
                if !overlap {
                    assert!(matches!(result, FlatBodyAdmission::Admitted));
                }
            });
            samples.push(work);
        }
        assert!(
            samples.iter().all(|work| *work <= samples[0] + 32),
            "overlap={overlap}: {samples:?}"
        );
    }
}

#[test]
fn legacy_composition_cost_tracks_the_delta_and_written_neighbors() {
    for axis in ["owners", "related", "aliases", "same token"] {
        let mut samples = Vec::new();
        for count in [4_u32, 16, 64] {
            let _session = crate::kernel::VerificationSession::enter();
            let pointer = Address::symbolic(Variable(8_798_100));
            let range = |base, start: u32| {
                ResourceFact::own_memory(crate::kernel::test_terms::int32_width_range(
                    base,
                    start,
                    start + 4,
                    1,
                ))
            };
            let token = ResourceFact::own(Resource::Token {
                name: "credit".into(),
                arguments: vec![].into(),
            });
            let mut facts = PureFactContext::new();
            let mut frame = ResourceContext::new_with_equalities(&facts)
                .unchecked_with_fact(range(pointer.clone(), 0));
            for index in 1..=count {
                let other = Address::symbolic(Variable(8_798_200 + u64::from(index)));
                match axis {
                    "aliases" => {
                        facts = facts.assume_condition_field(
                            StoredConditionTerm::address_equal(&pointer.clone(), &other),
                            true,
                        )
                    }
                    "related" => {
                        frame = frame.unchecked_with_fact(range(pointer.clone(), index * 16))
                    }
                    "same token" => {
                        frame =
                            frame.unchecked_with_fact(ResourceFact::View(token.resource().clone()))
                    }
                    _ => frame = frame.unchecked_with_fact(range(other, 0)),
                }
            }
            frame.admit_memory_input(&facts);
            let addition = if axis == "owners" || axis == "same token" {
                token
            } else {
                range(pointer.clone(), 4)
            };
            let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
                let _fast =
                    crate::kernel::search::FastOperationScope::enter("legacy checked delta");
                frame.clone().try_compose_with_fact(addition, &facts)
            });
            result.unwrap();
            samples.push(work);
        }
        assert!(samples[2] <= samples[0] * 3 + 96, "{axis}: {samples:?}");
    }
}

#[test]
fn unfolding_empty_owner_ignores_frame_size_and_endpoint_class_size() {
    use crate::kernel::test_terms as t;
    let mut samples = Vec::new();
    for size in [4_u64, 16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let endpoint = |index| t::int32_variable(8_810_000 + index);
        let mut facts = PureFactContext::new();
        for i in 0..size {
            facts = facts.assume_condition_field(
                t::root_condition::int32_equal(endpoint(i), endpoint(i + 1)),
                true,
            );
        }
        let instance = ResourceInstance::new(
            InstanceId::from_variable(Variable(8_811_000)),
            "empty".into(),
            vec![].into(),
            ResourceFieldSchema::new(vec![]).unwrap(),
            vec![].into(),
        )
        .unwrap();
        let base = Address::symbolic(Variable(8_811_001));
        let empty = ResourceFact::own_memory(t::int32_width_range(
            base.clone(),
            endpoint(0),
            endpoint(size),
            4,
        ));
        let frame = ResourceContext::new_with_equalities(&facts)
            .unchecked_with_fact(ResourceFact::own(Resource::Instance(instance.clone())))
            .unchecked_with_facts((0..size as u32).map(|i| {
                ResourceFact::own_memory(t::int32_width_range(base.clone(), i, i + 1, 4))
            }));
        frame.admit_memory_input(&facts);
        let (exit, work) = crate::instrumentation::measure_deterministic_work(|| {
            frame
                .unfold_instance_body(&instance, [empty], &facts)
                .unwrap()
                .unwrap()
        });
        assert_eq!(exit.facts().len(), size as usize);
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 48),
        "unfolding empty ownership: {samples:?}"
    );
}
