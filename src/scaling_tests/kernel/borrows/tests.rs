// Scaling tests of `src/kernel/borrows.rs` (module `tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

/// Asking which owner supplies a view reads only the facts its index
/// nominates, whether the answer is an owner, an observed one, or none.
#[test]
fn the_owner_supplying_a_view_is_found_without_a_scan() {
    let assumptions = PureFactContext::new();
    let view = memory(0, 4, false);
    let owner = memory(0, 8, true);
    let observed = memory(8, 16, true);
    let mut curves = [Vec::new(), Vec::new(), Vec::new()];
    for count in [4u32, 16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let unrelated = ResourceContext::new_with_equalities(&assumptions)
            .unchecked_with_fact(observed.clone())
            .unchecked_with_facts(
                (0..count).map(|index| memory(16 + 4 * index, 20 + 4 * index, true)),
            );
        for (curve, (resources, expected)) in curves.iter_mut().zip([
            (
                unrelated
                    .fork_with_equalities(&assumptions)
                    .unchecked_with_fact(owner.clone()),
                Some(&owner),
            ),
            (
                unrelated
                    .fork_with_equalities(&assumptions)
                    .unchecked_with_supported_facts(&observed, [view.clone()]),
                Some(&observed),
            ),
            (
                unrelated
                    .fork_with_equalities(&assumptions)
                    .unchecked_with_fact(view.clone()),
                None,
            ),
        ]) {
            resources.admit_memory_input(&assumptions);
            let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
                assert_eq!(
                    resources.owner_supplying_view(&view, &assumptions),
                    expected
                );
            });
            curve.push(work);
        }
    }
    for curve in curves {
        assert!(
            curve[3] <= curve[0] * 2 + 16,
            "finding a view's owner grew with unrelated owners: {curve:?}"
        );
    }
}

/// Asking whether an opened resource already held a view reads only that view's
/// occurrences, whatever other views and owners the path has.
#[test]
fn an_opened_resource_view_is_recognized_without_a_scan() {
    let assumptions = PureFactContext::new();
    let view = memory(0, 4, false);
    let mut curves = [Vec::new(), Vec::new()];
    for count in [4u32, 16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let resources = ResourceContext::new_with_equalities(&assumptions)
            .unchecked_with_facts((0..count).flat_map(|index| {
                [
                    memory(16 + 8 * index, 20 + 8 * index, true),
                    memory(20 + 8 * index, 24 + 8 * index, false),
                ]
            }))
            .unchecked_with_fact(view.clone());
        resources.admit_memory_input(&assumptions);
        let unrelated = (0..count).flat_map(|index| {
            resources.occurrences_for_fact(&memory(20 + 8 * index, 24 + 8 * index, false))
        });
        let mut state = ExecutionState::new().with_resource_context(resources.clone());
        state.record_opened_resource_views(unrelated);
        let mut opened = state.clone();
        opened.record_opened_resource_views(resources.occurrences_for_fact(&view));
        for (curve, (state, held)) in curves.iter_mut().zip([(state, false), (opened, true)]) {
            let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
                assert_eq!(state.opened_resource_held_view(&view, &assumptions), held);
            });
            curve.push(work);
        }
    }
    for curve in curves {
        assert!(
            curve[3] <= curve[0] * 2 + 16,
            "recognizing an opened view grew with unrelated views: {curve:?}"
        );
    }
}

/// One fixed view requirement, with independently varied irrelevant observations.
/// Measure both the planner's current selection expression and the real call.
/// Index preparation, resource insertion and borrow construction are outside both.
#[test]
fn parent_borrow_binding_selection_ignores_unbound_observations() {
    check_parent_binding_observation_scaling(&["early", "late", "two_bindings", "subrange"]);
}

#[test]
fn parent_borrow_binding_refusals_and_owner_selection_ignore_observations() {
    check_parent_binding_observation_scaling(&["unbound", "owner", "stale"]);
}

fn check_parent_binding_observation_scaling(cases: &[&str]) {
    let mut curves = Vec::new();
    for &case in cases {
        let mut samples = Vec::new();
        for count in [4usize, 16, 64, 256] {
            let _session = crate::kernel::VerificationSession::enter();
            let facts = PureFactContext::new();
            let owned = memory(0, 8, true);
            let view = memory(0, 8, false);
            let (mut ledger, caller, callee) = participants();
            let support = backing(&owned);
            let opening = ledger.lend(caller, caller, support, owned.clone()).unwrap();
            if case != "owner" {
                ledger = ledger.apply(&opening.transition).unwrap();
            }
            let mut binding = BorrowBinding {
                borrow: opening.borrow,
                scope: opening.scope,
                share: opening.root_share,
                support,
                viewed: view.clone(),
                hold: None,
            };
            let mut second_binding = None;
            if case == "two_bindings" {
                let (split, left, right) = ledger
                    .split(opening.root_share, caller, caller, caller)
                    .unwrap();
                ledger = ledger.apply(&split).unwrap();
                binding.share = left;
                second_binding = Some(BorrowBinding {
                    share: right,
                    ..binding.clone()
                });
            }
            if case == "stale" {
                ledger = ledger
                    .apply(&ledger.end(opening.scope, caller).unwrap())
                    .unwrap();
                let (recovery, _, _) = ledger.recover(opening.borrow, caller).unwrap();
                ledger = ledger.apply(&recovery).unwrap();
            }
            let (mut resources, occurrences) = ResourceContext::new_with_equalities(&facts)
                .unchecked_with_facts_and_occurrences(std::iter::repeat_n(view.clone(), count + 1));
            let first = occurrences[0].1;
            let last = occurrences[count].1;
            let mut bindings = BorrowBindings::default();
            let expected = match case {
                "early" | "two_bindings" | "subrange" => Some(first),
                "late" | "stale" => Some(last),
                _ => None,
            };
            if let Some(occurrence) = expected {
                bindings = bindings.with_inserted(occurrence, binding);
            }
            if let Some(binding) = second_binding {
                bindings = bindings.with_inserted(last, binding);
            }
            if case == "owner" {
                resources = resources.unchecked_with_fact(owned);
            }
            resources = resources.with_borrow_dependency_state(bindings.state());
            resources.admit_memory_input(&facts);
            let required = if case == "subrange" {
                memory(2, 4, false)
            } else {
                view.clone()
            };
            let requirements = [checked(required.clone())];
            let select = |bindings: &BorrowBindings| {
                bindings.select_bound_view(&required, &resources, &facts)
            };
            let mut queries = Vec::new();
            for _ in 0..3 {
                let ((selected, work), map_work) =
                    crate::persistent::measure_persistent_work(|| {
                        crate::instrumentation::measure_deterministic_work(|| select(&bindings))
                    });
                assert_eq!(selected, expected, "{case}, {count}");
                let ((plan, call_work), call_maps) =
                    crate::persistent::measure_persistent_work(|| {
                        crate::instrumentation::measure_deterministic_work(|| {
                            plan_stable_view_transfer_with_bindings(
                                &resources,
                                &requirements,
                                &facts,
                                &ledger,
                                caller,
                                callee,
                                &bindings,
                            )
                        })
                    });
                if matches!(case, "unbound" | "stale") {
                    assert_eq!(
                        plan,
                        Err(StableViewPlanError::Borrow(
                            BorrowRefusal::MissingBorrowBinding
                        )),
                        "{case}, {count}"
                    );
                } else {
                    assert!(plan.is_ok(), "{case}, {count}: {plan:?}");
                }
                queries.push((work, map_work, call_work, call_maps));
            }
            if case == "late" {
                let child = bindings.without(last);
                assert_eq!(select(&child), None);
                assert_eq!(select(&bindings), Some(last));
                assert!(
                    plan_stable_view_transfer_with_bindings(
                        &resources,
                        &requirements,
                        &facts,
                        &ledger,
                        caller,
                        callee,
                        &child,
                    )
                    .is_err(),
                    "removing the binding cannot promote an observation"
                );
            }
            samples.push((count, queries));
        }
        eprintln!(
            "parent binding {case} (count; selection work/maps, call work/maps): {samples:?}"
        );
        curves.push((case, samples));
    }
    for (case, samples) in &curves {
        assert!(
            samples[3]
                .1
                .iter()
                .zip(&samples[0].1)
                .all(|(large, small)| {
                    large.0 <= small.0 + 64
                        && large.1 <= small.1 * 3 + 256
                        && large.2 <= small.2 + 64
                        && large.3 <= small.3 + 512
                }),
            "parent binding selection scans observations ({case}): {samples:?}"
        );
    }
}

/// Binding updates, including replacements and removals, maintain persistent
/// indexes. Query cost depends on indexed depth, not the number of bindings.
#[test]
fn bound_view_selection_is_indexed_and_branch_local() {
    let mut costs = Vec::new();
    for count in [4u32, 16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let facts = PureFactContext::new();
        let view = memory(0, 8, false);
        let (ledger, caller, _) = participants();
        let owner = memory(0, 8, true);
        let opening = ledger.lend(caller, caller, backing(&owner), owner).unwrap();
        let template = BorrowBinding {
            borrow: opening.borrow,
            scope: opening.scope,
            share: opening.root_share,
            support: opening.description.support(),
            viewed: view.clone(),
            hold: None,
        };
        let (mut resources, first) = ResourceContext::new_with_equalities(&facts)
            .unchecked_with_facts_and_occurrences([view.clone()]);
        let selected = first[0].1;
        let sole_live_view = resources.clone();
        let mut bindings = BorrowBindings::default().with_inserted(selected, template.clone());
        for index in 0..count {
            let other = memory(16 + index * 8, 24 + index * 8, false);
            let (next, occurrences) =
                resources.unchecked_with_facts_and_occurrences([other.clone()]);
            resources = next;
            bindings = bindings.with_inserted(
                occurrences[0].1,
                BorrowBinding {
                    viewed: other,
                    ..template.clone()
                },
            );
        }
        resources.admit_memory_input(&facts);
        let (found, work) = crate::persistent::measure_persistent_work(|| {
            bindings.select_bound_view(&view, &resources, &facts)
        });
        assert_eq!(found, Some(selected));
        // Retained metadata may outlive its resource occurrence, as at loop
        // entry. The live-view index selects the one covering occurrence;
        // there is no scan of the old metadata or of other live views.
        sole_live_view.admit_memory_input(&facts);
        let subrange = memory(2, 4, false);
        assert_eq!(bindings.bound_view_candidate(&subrange), None);
        let (live, live_work) = crate::persistent::measure_persistent_work(|| {
            bindings.select_bound_view(&subrange, &sole_live_view, &facts)
        });
        assert_eq!(live, Some(selected));
        assert_eq!(
            bindings.select_bound_view(&subrange, &resources, &facts),
            Some(selected)
        );
        costs.push((work, live_work));
        let removed = bindings.without(selected);
        assert_eq!(removed.bound_view_candidate(&view), None);
        assert_eq!(bindings.bound_view_candidate(&view), Some(selected));
        let replacement = memory(4000, 4008, false);
        let replaced = bindings.with_inserted(
            selected,
            BorrowBinding {
                viewed: replacement.clone(),
                ..template
            },
        );
        assert_eq!(replaced.bound_view_candidate(&view), None);
        assert_eq!(replaced.bound_view_candidate(&replacement), Some(selected));
        // A nominated identity with the wrong held view is not authority.
        assert_eq!(
            replaced.select_bound_view(&replacement, &resources, &facts),
            None
        );
        assert_eq!(
            bindings.select_bound_view(&view, &resources, &facts),
            Some(selected)
        );
    }
    assert!(costs[3].0 <= costs[0].0 * 3 + 128, "{costs:?}");
    assert!(costs[3].1 <= costs[0].1 + 128, "{costs:?}");
}

#[test]
fn memory_split_origin_lookup_does_not_follow_successive_splits() {
    let mut samples = Vec::new();
    for count in [4u32, 16, 64] {
        let _session = crate::kernel::VerificationSession::enter();
        let assumptions = PureFactContext::new();
        let owner = memory(0, count + 2, true);
        let mut resources =
            ResourceContext::new_with_equalities(&assumptions).unchecked_with_fact(owner.clone());
        let original = resources.occurrences_for_fact(&owner)[0];
        let mut origins = MemorySplitOrigins::default();
        for start in 0..count {
            let (next, _, next_origins) = resources
                .reserve_owned_memory_fragments_with_origins(
                    &memory(start, start + 1, true),
                    &assumptions,
                    &origins,
                )
                .unwrap();
            resources = next;
            origins = next_origins;
        }
        let (remaining, _) = resources
            .directly_supporting_owned_entry(&memory(count, count + 2, true), &assumptions)
            .unwrap();
        let mut queries = Vec::new();
        for _ in 0..3 {
            let ((source, work), map_work) = crate::persistent::measure_persistent_work(|| {
                crate::instrumentation::measure_deterministic_work(|| origins.origin_of(remaining))
            });
            assert_eq!(source, original);
            queries.push((work, map_work));
        }
        samples.push(queries);
    }
    assert!(
        samples.windows(2).all(|pair| pair[0] == pair[1]),
        "origin lookup follows split history: {samples:?}"
    );
}

/// A fixed call consumes one half of an owner and borrows the other. Extra
/// observations of the borrowed slice are not alternative owned authority.
#[test]
fn split_owner_reconciliation_ignores_duplicate_observations() {
    let mut curves = Vec::new();
    for count in [4usize, 16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let assumptions = PureFactContext::new();
        let owner = memory(0, 8, true);
        let read = memory(6, 8, false);
        let selected = memory(6, 8, true);
        let resources = ResourceContext::new_with_equalities(&assumptions)
            .unchecked_with_fact(owner.clone())
            .unchecked_with_facts(std::iter::repeat_n(read.clone(), count));
        resources.admit_memory_input(&assumptions);
        let original = resources.occurrences_for_fact(&owner)[0];
        let mut consume = checked(memory(0, 4, true));
        consume.role = ResourceTransferRole::Consume;
        let requirements = [consume, checked(read)];
        let (ledger, caller, callee) = participants();
        let (residual, _, origins) = resources
            .clone()
            .reserve_owned_memory_fragments_with_origins(
                &requirements[0].fact,
                &assumptions,
                &MemorySplitOrigins::default(),
            )
            .expect("reserve the write and retain residual origins");
        let (remaining, _) = residual
            .directly_supporting_owned_entry(&selected, &assumptions)
            .expect("remaining read support");
        let mut helper_work = Vec::new();
        let mut helper_map_work = Vec::new();
        let mut call_map_work = Vec::new();
        let mut call_work = Vec::new();
        for _ in 0..3 {
            let ((other, units), map_units) = crate::persistent::measure_persistent_work(|| {
                crate::instrumentation::measure_deterministic_work(|| {
                    origins.origin_of(remaining) == original
                })
            });
            assert!(other);
            helper_work.push(units);
            helper_map_work.push(map_units);
            let ((plan, units), map_units) = crate::persistent::measure_persistent_work(|| {
                crate::instrumentation::measure_deterministic_work(|| {
                    plan_stable_view_transfer(
                        &resources,
                        &requirements,
                        &assumptions,
                        &ledger,
                        caller,
                        callee,
                    )
                })
            });
            let plan = plan.expect("disjoint write and view retain their original owner");
            assert_eq!(plan.stable_views().len(), 1);
            call_work.push(units);
            call_map_work.push(map_units);
        }
        // An independent equal-looking owner cannot acquire this origin.
        let child = resources.clone().unchecked_with_fact(selected.clone());
        let other = child.occurrences_for_fact(&selected)[0];
        assert_ne!(origins.origin_of(other), original);
        assert_eq!(origins.origin_of(remaining), original);
        curves.push((
            count,
            helper_work,
            call_work,
            helper_map_work,
            call_map_work,
        ));
    }
    eprintln!("split-owner reconciliation (count/helper/call/helper maps/call maps): {curves:?}");
    assert!(
        curves[3]
            .3
            .iter()
            .zip(&curves[0].3)
            .all(|(large, small)| *large <= *small * 3 + 128),
        "alternative-owner query traverses observations: {curves:?}"
    );
    assert!(
        curves.windows(2).all(|pair| pair[0]
            .1
            .iter()
            .zip(&pair[1].1)
            .all(|(small, large)| *large <= *small + 32)),
        "alternative-owner query scans observations: {curves:?}"
    );
    assert!(
        curves[3]
            .4
            .iter()
            .zip(&curves[0].4)
            .all(|(large, small)| *large <= *small + 1200),
        "complete call scans observations: {curves:?}"
    );
}

#[test]
fn concrete_view_carrier_recovery_ignores_unrelated_owners() {
    let mut samples = Vec::new();
    for size in [0u64, 16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let assumptions = PureFactContext::new();
        let (owner, requested) = opaque_memory_borrow_fixture();
        let requested = requested.fact.memory_own_range().unwrap();
        let views = [
            checked(ResourceFact::view_memory(requested.clone())),
            checked(ResourceFact::view_memory(
                crate::kernel::test_terms::int32_literal_range(requested.base().clone(), 2, 3)
                    .with_carrier_of(requested),
            )),
        ];
        let mut resources = ResourceContext::new().unchecked_with_fact(owner.clone());
        for extra in 0..size {
            resources = resources.unchecked_with_fact(ResourceFact::own_memory(
                crate::kernel::test_terms::int32_literal_range(
                    Address::new(
                        format!("unrelated-view-carrier-{extra}").into(),
                        AddressOffset::constant(0),
                    ),
                    0,
                    4,
                ),
            ));
        }
        let (ledger, caller, callee) = participants();
        let (recovery, work) = crate::instrumentation::measure_deterministic_work(|| {
            plan_stable_view_transfer(&resources, &views, &assumptions, &ledger, caller, callee)?
                .recover_stable_views(&assumptions, &BTreeMap::new(), &[])
        });
        assert!(
            recovery
                .unwrap()
                .resources
                .satisfies_fact(&owner, &assumptions)
        );
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] * 4),
        "concrete-view recovery work grew with unrelated owners: {samples:?}"
    );
}

#[test]
fn partial_borrow_carrier_return_ignores_unrelated_owners() {
    let mut samples = Vec::new();
    for size in [0u64, 16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let assumptions = PureFactContext::new();
        let (owner, requested) = opaque_memory_borrow_fixture();
        let mut resources = ResourceContext::new().unchecked_with_fact(owner.clone());
        for extra in 0..size {
            let range = crate::kernel::test_terms::int32_literal_range(
                Address::new(
                    format!("unrelated-carrier-{extra}").into(),
                    AddressOffset::constant(0),
                ),
                0,
                4,
            );
            resources = resources.unchecked_with_fact(ResourceFact::own_memory(range));
        }
        let (ledger, caller, callee) = participants();
        let (plan, work) = crate::instrumentation::measure_deterministic_work(|| {
            plan_stable_view_transfer(
                &resources,
                &[requested],
                &assumptions,
                &ledger,
                caller,
                callee,
            )
        });
        let plan = plan.unwrap();
        let returned = plan.canonical_transferred_ownership[0].as_ref().unwrap();
        assert_eq!(
            returned.memory_own_range().unwrap().access_provenance(),
            owner.memory_own_range().unwrap().access_provenance()
        );
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] * 4),
        "partial-borrow work grew with unrelated owners: {samples:?}"
    );
}

#[test]
fn mutex_contract_input_checks_ignore_unrelated_roots_at_multiple_sizes() {
    let mut samples = Vec::new();
    for size in [16, 64, 256] {
        let (mut ledger, holder, input, description) = abstract_mutex_input();
        let fact = ledger.mutex_use_resource(input.usage, holder).unwrap();
        let mut resources = ResourceContext::new().unchecked_with_fact(fact);
        for index in 0..size {
            let (next, other) = ledger
                .borrowed_mutex_use_input(
                    holder,
                    backing(&owned("unrelated")),
                    Address::symbolic(Variable(1000 + index)),
                )
                .unwrap();
            ledger = next;
            resources = resources
                .unchecked_with_fact(ledger.mutex_use_resource(other.usage, holder).unwrap());
        }
        let (((), work), persistent) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                let (child_state, child) = ledger
                    .reborrow_mutex_use(input.usage, holder, holder)
                    .unwrap();
                let (held, hold) = child_state
                    .hold_mutex_use(child.usage, &description, holder)
                    .unwrap();
                let released = held.release(hold, holder).unwrap();
                let (returned, _) = released
                    .end_mutex_reborrow_with_parent(&child, holder)
                    .unwrap();
                returned
                    .check_mutex_use_input_return(&input, holder, &resources)
                    .unwrap();
            })
        });
        samples.push((size, work, persistent));
    }
    for pair in samples.windows(2) {
        assert!(
            pair[1].1 <= pair[0].1 * 2 && pair[1].2 <= pair[0].2 * 2,
            "mutex input boundary scans unrelated roots: {samples:?}"
        );
    }
}

#[test]
fn mutex_use_deep_reborrows_scale_without_ancestry_walks() {
    let mut samples = Vec::new();
    for depth in [16, 32, 64, 128] {
        let (ledger, owner, _) = participants();
        let live = mutex_owner(Some(1));
        let (mut ledger, root) = ledger
            .lend_mutex_use(owner, owner, backing(&live), live.clone())
            .unwrap();
        let (((), work), persistent_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                let mut parent = root.usage;
                let mut children = Vec::new();
                for _ in 0..depth {
                    let (next, child) = ledger.reborrow_mutex_use(parent, owner, owner).unwrap();
                    ledger = next;
                    let (held, hold) = ledger.hold_mutex_use(child.usage, &live, owner).unwrap();
                    ledger = held.release(hold, owner).unwrap();
                    parent = child.usage;
                    children.push(child);
                }
                for child in children.iter().rev() {
                    ledger = ledger.end_mutex_reborrow(child, owner).unwrap();
                }
            })
        });
        let (ledger, recovered) = ledger.recover_mutex_use(&root, owner).unwrap();
        assert_eq!(recovered, live);
        assert!(ledger.invariant_holds());
        samples.push((depth, work, persistent_work));
    }
    for pair in samples.windows(2) {
        assert!(
            pair[1].1 <= pair[0].1 * 3 && pair[1].2 <= pair[0].2 * 3,
            "mutex reborrow work grows with ancestry: {samples:?}"
        );
    }
}

#[test]
fn lifetime_holds_scale_with_selected_shares() {
    let mut samples = Vec::new();
    for size in [16, 32, 64, 128] {
        let (mut ledger, owner, reader) = participants();
        let mut bindings = Vec::new();
        for i in 0..size {
            let fact = owned(&format!("lifetime-{i}"));
            let support = backing(&fact);
            let opening = ledger.lend(owner, reader, support, fact).unwrap();
            ledger = ledger.apply(&opening.transition).unwrap();
            bindings.push(BorrowAuthorityBinding {
                borrow: opening.borrow,
                scope: opening.scope,
                share: opening.root_share,
                support,
            });
        }
        let (((), work), persistent_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                for binding in bindings {
                    let (held, hold, _) = ledger
                        .hold_authority_with_transition(binding, reader)
                        .unwrap();
                    ledger = held.release(hold, reader).unwrap();
                }
            })
        });
        assert!(ledger.invariant_holds());
        samples.push((size, work, persistent_work));
    }
    for pair in samples.windows(2) {
        assert!(
            pair[1].1 <= pair[0].1 * 3 && pair[1].2 <= pair[0].2 * 3,
            "lifetime holds scan unrelated borrows: {samples:?}"
        );
    }
}

#[test]
fn completed_call_history_does_not_slow_outer_ledger_lookup() {
    let assumptions = PureFactContext::new();
    let owner = memory(0, 4, true);
    let caller_resources = ResourceContext::new().unchecked_with_fact(owner);
    let (ledger, caller, callee) = participants();
    let plan = plan_stable_view_transfer(
        &caller_resources,
        &[checked(memory(0, 2, false))],
        &assumptions,
        &ledger,
        caller,
        callee,
    )
    .unwrap();
    let recovery = plan
        .clone()
        .recover_stable_views(&assumptions, &BTreeMap::new(), &[])
        .unwrap();
    let evidence = Arc::new(CheckedBorrowCallEvidence::new(
        plan,
        recovery.ledger,
        recovery.terminal_ledger,
        recovery.transitions,
        recovery.hold_base_ledger,
        recovery.hold_transitions,
    ));
    let mut samples = Vec::new();
    for size in [16_usize, 32, 64, 128] {
        let mut sequence = empty_checked_borrow_evidence_sequence();
        for _ in 0..size {
            sequence = append_checked_borrow_evidence(&sequence, Some(evidence.clone()));
        }
        let ((valid, recovered), work) = crate::persistent::measure_persistent_work(|| {
            (
                sequence.is_valid(),
                sequence.recovered_ledger_for(&ledger, caller, false),
            )
        });
        assert!(valid);
        assert_eq!(recovered, Some(ledger.clone()));
        samples.push((size, work));
    }
    for pair in samples.windows(2) {
        assert!(
            pair[1].1 <= pair[0].1.saturating_mul(2).saturating_add(8),
            "outer ledger lookup grew with completed history: {samples:?}"
        );
    }
}

#[test]
fn deep_split_read_join_work_scales_with_explicit_tree_delta() {
    let mut samples = Vec::new();
    for depth in [16_usize, 32, 64, 128] {
        let (base, owner, _reader) = participants();
        let escrow = owned("deep-tree");
        let opening = base.lend(owner, owner, backing(&escrow), escrow).unwrap();
        let mut ledger = base.apply(&opening.transition).unwrap();
        let (((), work), persistent_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                let mut current = opening.root_share;
                let mut parents = Vec::with_capacity(depth);
                let mut siblings = Vec::with_capacity(depth);
                for _ in 0..depth {
                    let (split, left, right) = ledger.split(current, owner, owner, owner).unwrap();
                    ledger = ledger.apply(&split).unwrap();
                    parents.push(current);
                    siblings.push(right);
                    current = left;
                }
                assert!(ledger.permits_view(
                    owner,
                    &opening.description,
                    current,
                    &PureFactContext::new()
                ));
                for (parent, sibling) in parents.into_iter().zip(siblings).rev() {
                    let join = ledger.join(current, sibling, owner).unwrap();
                    ledger = ledger.apply(&join).unwrap();
                    current = parent;
                }
                assert_eq!(current, opening.root_share);
                assert!(ledger.invariant_holds());
            })
        });
        samples.push((depth, work, persistent_work));
    }
    for pair in samples.windows(2) {
        assert!(
            pair[1].1 <= pair[0].1.saturating_mul(3) && pair[1].2 <= pair[0].2.saturating_mul(3),
            "deep split/read/join work exceeded the explicit tree delta: {samples:?}"
        );
    }
}

#[test]
fn dependency_updates_scale_with_changed_scope_entries() {
    let mut samples = Vec::new();
    for size in [16_usize, 32, 64, 128] {
        let (mut ledger, owner, reader) = participants();
        let borrower = ledger.fresh_participant().unwrap();
        let mut bindings = Vec::with_capacity(size);
        for index in 0..size {
            let fact = owned(&format!("dependency-parent-{index}"));
            let parent = ledger.lend(owner, reader, backing(&fact), fact).unwrap();
            ledger = ledger.apply(&parent.transition).unwrap();
            bindings.push(BorrowBinding {
                borrow: parent.borrow,
                scope: parent.scope,
                share: parent.root_share,
                support: parent.description.support,
                viewed: parent.description.viewed.clone(),
                hold: None,
            });
        }
        // Each reborrow adds one dependency to its own parent scope among
        // `size` unrelated open scopes.
        let (((), work), persistent_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                for binding in &bindings {
                    let child = ledger.reborrow(binding.clone(), reader, borrower).unwrap();
                    ledger = ledger.apply(&child.transition).unwrap();
                }
            })
        });
        samples.push((size, work, persistent_work));
    }
    for pair in samples.windows(2) {
        assert!(
            pair[1].1 <= pair[0].1.saturating_mul(3) && pair[1].2 <= pair[0].2.saturating_mul(3),
            "dependency updates visited unrelated scope entries: {samples:?}"
        );
    }
}

/// Lending the piece an owned part leaves of a symbolic owner costs the views
/// asked for, not the caller's other owners.
#[test]
fn lending_the_rest_of_a_symbolic_owner_follows_its_views() {
    use crate::kernel::test_terms as t;
    let [split, end] = [72_010, 72_011].map(|id| t::uint64_var(Variable(id)));
    let zero = || t::uint64_literal(0);
    let less = t::root_condition::uint64_less_equal;
    let assumptions = PureFactContext::new()
        .assume_condition_field(less(zero(), split.clone()), true)
        .assume_condition_field(less(split.clone(), end.clone()), true);
    let range = |start: &crate::kernel::KernelTerm, end: &crate::kernel::KernelTerm| {
        let base = Address::new("symbolic-owner".into(), AddressOffset::constant(0));
        t::uint64_range(base, start.clone(), end.clone(), 1)
    };
    let work = |unrelated: usize, views: usize| {
        let ledger = BorrowLedger::new();
        let caller = ledger.fresh_participant().unwrap();
        let callee = ledger.fresh_participant().unwrap();
        let mut resources = ResourceContext::new_with_equalities(&assumptions)
            .unchecked_with_fact(ResourceFact::own_memory(range(&zero(), &end)));
        for index in 0..unrelated {
            resources = resources.unchecked_with_fact(owned(&format!("unrelated-{index:04}")));
        }
        let mut requirements = vec![checked(ResourceFact::own_memory(range(&zero(), &split)))];
        requirements
            .extend((0..views).map(|_| checked(ResourceFact::view_memory(range(&split, &end)))));
        let (plan, work) = crate::instrumentation::measure_deterministic_work(|| {
            plan_stable_view_transfer(
                &resources,
                &requirements,
                &assumptions,
                &ledger,
                caller,
                callee,
            )
        });
        assert_eq!(plan.expect("the rest is lent").stable_views().len(), views);
        work
    };
    let ambient = [8, 32, 128].map(|unrelated| work(unrelated, 2));
    assert!(
        ambient[2] <= ambient[0] + 16,
        "lending a piece visited unrelated owners: {ambient:?}"
    );
    let related = [4, 8, 16, 32].map(|views| work(8, views));
    for pair in related.windows(2) {
        assert!(
            pair[1] <= pair[0].saturating_mul(3),
            "views of one piece were compared pairwise: {related:?}"
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.2s in the parallel gate"]
fn disjoint_memory_view_clustering_has_linear_overlap_work() {
    let assumptions = PureFactContext::new();
    let mut samples = Vec::new();
    for size in [16_usize, 32, 64, 128] {
        let ledger = BorrowLedger::new();
        let caller = ledger.fresh_participant().unwrap();
        let callee = ledger.fresh_participant().unwrap();
        let caller_resources =
            ResourceContext::new().unchecked_with_fact(memory(0, (size * 2 + 1) as u32, true));
        let requirements = (0..size)
            .map(|index| checked(memory((index * 2) as u32, (index * 2 + 1) as u32, false)))
            .collect::<Vec<_>>();
        let (plan, work) = crate::instrumentation::measure_deterministic_work(|| {
            plan_stable_view_transfer(
                &caller_resources,
                &requirements,
                &assumptions,
                &ledger,
                caller,
                callee,
            )
        });
        let plan = plan.expect("disjoint concrete views should form independent borrows");
        assert_eq!(plan.stable_views().len(), size);
        samples.push((size, work));
    }
    for pair in samples.windows(2) {
        assert!(
            pair[1].1 <= pair[0].1.saturating_mul(3),
            "disjoint view clustering compared unrelated candidates: {samples:?}"
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 3s in the parallel gate"]
fn overlapping_memory_view_clustering_handles_chains_and_equal_starts() {
    let assumptions = PureFactContext::new();
    let mut chain_samples = Vec::new();
    let mut equal_start_samples = Vec::new();
    for size in [4_usize, 8, 16, 32] {
        let ledger = BorrowLedger::new();
        let caller = ledger.fresh_participant().unwrap();
        let callee = ledger.fresh_participant().unwrap();
        let mut caller_resources = ResourceContext::new();
        let mut chain_requirements = Vec::with_capacity(size * 3);
        let mut equal_requirements = Vec::with_capacity(size * 3);
        for index in 0..size {
            // Keep lexicographic address order stable as the fixture grows.
            // Each size has its own names: a name an earlier size used costs
            // less, so shared names would compare warm groups with cold ones.
            let base = Address::new(
                crate::kernel::AddressBase::Concrete(format!("overlap-{size:02}-{index:02}")),
                AddressOffset::constant(0),
            );
            let owner = ResourceFact::own_memory(crate::kernel::test_terms::int32_literal_range(
                base.clone(),
                0,
                6,
            ));
            caller_resources = caller_resources.unchecked_with_fact(owner);
            let view = |start, end| {
                checked(ResourceFact::view_memory(
                    crate::kernel::test_terms::int32_literal_range(base.clone(), start, end),
                ))
            };
            // Three clauses form a transitive overlap chain. Keeping the
            // chain bounded avoids making resource validity itself the
            // measured axis while the number of independent chains grows.
            chain_requirements.extend([view(0, 3), view(2, 5), view(4, 6)]);
            equal_requirements.extend([view(0, 2), view(0, 2), view(0, 2)]);
        }
        let (chain, chain_work) = crate::instrumentation::measure_deterministic_work(|| {
            plan_stable_view_transfer(
                &caller_resources,
                &chain_requirements,
                &assumptions,
                &ledger,
                caller,
                callee,
            )
        });
        let chain = chain.expect("overlapping chains should share backing borrows");
        assert_eq!(chain.stable_views().len(), size * 3);
        chain_samples.push((size, chain_work));

        let (equal_start, equal_start_work) =
            crate::instrumentation::measure_deterministic_work(|| {
                plan_stable_view_transfer(
                    &caller_resources,
                    &equal_requirements,
                    &assumptions,
                    &ledger,
                    caller,
                    callee,
                )
            });
        let equal_start = equal_start.expect("equal-start views should share backing borrows");
        assert_eq!(equal_start.stable_views().len(), size * 3);
        equal_start_samples.push((size, equal_start_work));
    }
    for samples in [&chain_samples, &equal_start_samples] {
        for pair in samples.windows(2) {
            assert!(
                pair[1].1 <= pair[0].1.saturating_mul(3),
                "overlap clustering work exceeded its explicit view delta: {samples:?}"
            );
        }
    }
    {
        let costs = chain_samples
            .iter()
            .map(|(_, work)| *work)
            .collect::<Vec<_>>();
        let linear = |costs: &[usize]| {
            costs.windows(3).all(|triple| {
                let first = triple[1] - triple[0];
                let second = triple[2] - triple[1];
                second <= first * 2 + 128
            })
        };
        assert!(linear(&costs), "transition work: {costs:?}");
        let rescanned = chain_samples
            .iter()
            .map(|(size, work)| work + size * size)
            .collect::<Vec<_>>();
        assert!(
            !linear(&rescanned),
            "the smaller fixture must detect quadratic transition work: {costs:?}"
        );
    }
    {
        let costs = equal_start_samples
            .iter()
            .map(|(_, work)| *work)
            .collect::<Vec<_>>();
        let linear = |costs: &[usize]| {
            costs.windows(3).all(|triple| {
                let first = triple[1] - triple[0];
                let second = triple[2] - triple[1];
                second <= first * 2 + 128
            })
        };
        assert!(linear(&costs), "transition work: {costs:?}");
        let rescanned = equal_start_samples
            .iter()
            .map(|(size, work)| work + size * size)
            .collect::<Vec<_>>();
        assert!(
            !linear(&rescanned),
            "the smaller fixture must detect quadratic transition work: {costs:?}"
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 5s in the parallel gate"]
fn borrow_certificate_recheck_scales_with_explicit_transition_delta() {
    let assumptions = PureFactContext::new();
    let mut samples = Vec::new();
    for size in [4_usize, 8, 16, 32] {
        let ledger = BorrowLedger::new();
        let caller = ledger.fresh_participant().unwrap();
        let callee = ledger.fresh_participant().unwrap();
        let caller_resources =
            ResourceContext::new().unchecked_with_fact(memory(0, (size * 2 + 1) as u32, true));
        let requirements = (0..size)
            .map(|index| checked(memory((index * 2) as u32, (index * 2 + 1) as u32, false)))
            .collect::<Vec<_>>();
        let plan = plan_stable_view_transfer(
            &caller_resources,
            &requirements,
            &assumptions,
            &ledger,
            caller,
            callee,
        )
        .unwrap();
        let planned_ledger = plan.ledger.clone();
        let recovery = plan
            .clone()
            .recover_stable_views(&assumptions, &BTreeMap::new(), &[])
            .unwrap();
        let evidence = CheckedBorrowCallEvidence::new(
            plan,
            recovery.ledger,
            recovery.terminal_ledger,
            recovery.transitions,
            recovery.hold_base_ledger,
            recovery.hold_transitions,
        );
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            evidence
                .recheck(&ledger, Some(caller), &planned_ledger, Some(callee))
                .unwrap();
        });
        samples.push((size, work));
    }
    for pair in samples.windows(2) {
        assert!(
            pair[1].1 <= pair[0].1.saturating_mul(3),
            "certificate recheck work exceeded its explicit transition delta: {samples:?}"
        );
    }
    {
        let costs = samples.iter().map(|(_, work)| *work).collect::<Vec<_>>();
        let linear = |costs: &[usize]| {
            costs.windows(3).all(|triple| {
                let first = triple[1] - triple[0];
                let second = triple[2] - triple[1];
                second <= first * 2 + 128
            })
        };
        assert!(linear(&costs), "transition work: {costs:?}");
        let rescanned = samples
            .iter()
            .map(|(size, work)| work + size * size)
            .collect::<Vec<_>>();
        assert!(
            !linear(&rescanned),
            "the smaller fixture must detect quadratic transition work: {costs:?}"
        );
    }
}

#[test]
fn offset_alias_overlap_uses_exact_bytes_and_ignores_unrelated_facts() {
    use crate::kernel::{Address, AddressOffset, StoredConditionTerm};
    let p = Address::new("overlap".into(), AddressOffset::constant(0));
    let q = p.with_offset(crate::kernel::test_terms::int32_var_offset(
        Variable(600),
        1,
    ));
    let protected = crate::kernel::test_terms::int32_literal_range(p.clone(), 0, 1);
    let mut samples = Vec::new();
    let sizes = [4u64, 16, 64, 256];
    for size in sizes {
        let mut assumptions = PureFactContext::new();
        for index in 0..size {
            assumptions = assumptions.assume_condition_field(
                crate::kernel::test_terms::root_condition::int32_equal(
                    crate::kernel::test_terms::int32_var(Variable(1000 + index)),
                    crate::kernel::test_terms::int32_literal(0),
                ),
                true,
            );
        }
        for (offset, width, overlaps) in [
            (3, 1, true),
            (4, 1, false),
            (-1, 2, true),
            (4_294_967_297, 8, false),
        ] {
            let equality = StoredConditionTerm::address_offset_equal(
                &q.offset.clone(),
                &AddressOffset::constant(offset),
            );
            let context = assumptions
                .clone()
                .assume_condition_field(equality.clone(), true);
            let query = crate::kernel::test_terms::int32_width_range(q.clone(), 0, 1, width);
            let (actual, work) = crate::instrumentation::measure_deterministic_work(|| {
                protected_range_proven_overlapping(&query, &protected, &context)
            });
            assert_eq!(actual, overlaps);
            if offset == 3 {
                samples.push(work);
            }
            assert!(
                assumptions
                    .exact_pointer_offset_aliases(&q)
                    .next()
                    .is_none()
            );
        }
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] * 2 + 16),
        "overlap query scanned unrelated facts: {samples:?}"
    );
    let indexed = |costs: &[usize]| costs.iter().all(|work| *work <= costs[0] + 32);
    assert!(indexed(&samples), "{samples:?}");
    let rescanned = samples
        .iter()
        .zip(sizes)
        .map(|(work, size)| work + usize::try_from(size).unwrap())
        .collect::<Vec<_>>();
    assert!(
        !indexed(&rescanned),
        "the smaller overlap fixture must detect unrelated fact visits: {samples:?}"
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.2s in the parallel gate"]
fn joint_fragment_reservation_does_not_scan_ambient_memory_with_scalar_equalities() {
    let facts = PureFactContext::new().assume_condition_field(
        crate::kernel::test_terms::root_condition::int32_equal(
            crate::kernel::test_terms::int32_var(Variable(944_023)),
            crate::kernel::test_terms::int32_literal(7),
        ),
        true,
    );
    assert!(facts.equality_graph.has_term_equivalences());
    let (ledger, caller, callee) = participants();
    let required = checked(memory(0, 4, true));
    let mut samples = Vec::new();
    for count in [16, 64, 256, 1024] {
        let mut resources = ResourceContext::new_with_equalities(&facts)
            .unchecked_with_fact(memory(0, 2, true))
            .unchecked_with_fact(memory(2, 3, true))
            .unchecked_with_fact(memory(3, 4, true));
        for index in 0..count {
            resources =
                resources.unchecked_with_fact(memory(8192 + index * 2, 8193 + index * 2, true));
        }
        let ((plan, work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                plan_stable_view_transfer(
                    &resources,
                    std::slice::from_ref(&required),
                    &facts,
                    &ledger,
                    caller,
                    callee,
                )
                .unwrap()
            })
        });
        assert_eq!(plan.reserved_ownership_supports.len(), 3);
        samples.push((work, map_work));
    }
    assert!(
        samples[3].0 <= samples[0].0 * 2 + 64,
        "ambient ownership scan: {samples:?}"
    );
    assert!(
        samples[3].1 <= samples[0].1 * 4 + 256,
        "ambient index scan: {samples:?}"
    );
}

#[test]
fn active_memory_witness_ignores_unrelated_live_borrows() {
    let mut samples = Vec::new();
    for size in [16_usize, 32, 64, 128] {
        let (mut ledger, owner, reader) = participants();
        for index in 0..size {
            let owned_range = memory((index * 2) as u32, (index * 2 + 1) as u32, true);
            let opening = ledger
                .lend(owner, reader, backing(&owned_range), owned_range)
                .unwrap();
            ledger = ledger.apply(&opening.transition).unwrap();
        }
        let query = memory(0, 1, false).memory_range().unwrap().clone();
        let (borrow, work) = crate::instrumentation::measure_deterministic_work(|| {
            ledger.first_active_memory_overlap(&query).unwrap()
        });
        assert!(borrow.is_some());
        samples.push((size, work));
    }
    for pair in samples.windows(2) {
        assert!(
            pair[1].1 <= pair[0].1.saturating_mul(2).saturating_add(8),
            "active interval candidates scanned unrelated live borrows: {samples:?}"
        );
    }
}

/// A view no single owner covers, over owned pieces of different element
/// widths that tile it, is explicitly composed before it is lent. The
/// composition reads only the pieces under the view, never the unrelated owners
/// beside them.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.7s in the parallel gate"]
fn mixed_width_view_backing_joins_only_its_own_pieces() {
    let (ledger, caller, callee) = participants();
    let piece = |start: u32, end: u32, width: u32| {
        ResourceFact::own_memory(crate::kernel::test_terms::int32_width_range(
            Address::new("buffer".into(), AddressOffset::constant(0)),
            start,
            end,
            width,
        ))
    };
    let required = checked(memory(0, 4, false));
    let facts = PureFactContext::new();
    let mut samples = Vec::new();
    for count in [16, 64, 256, 1024] {
        // Bytes 0..8 as bytes, then bytes 8..16 as two int32 cells.
        let mut resources = ResourceContext::new_with_equalities(&facts)
            .unchecked_with_fact(piece(0, 8, 1))
            .unchecked_with_fact(piece(2, 4, 4));
        for index in 0..count {
            resources =
                resources.unchecked_with_fact(memory(8192 + index * 2, 8193 + index * 2, true));
        }
        let ((plan, work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                // Explicit owned composition, as a fold/unfold before the call.
                let owner = memory(0, 4, true);
                let composed = resources
                    .clone()
                    .without_fact_incrementally(&owner, &facts)
                    .unwrap()
                    .try_compose_into_valid_context_delaying_normalization([owner], &facts)
                    .unwrap();
                plan_stable_view_transfer(
                    &composed,
                    std::slice::from_ref(&required),
                    &facts,
                    &ledger,
                    caller,
                    callee,
                )
                .unwrap()
            })
        });
        assert_eq!(plan.stable_views().len(), 1);
        samples.push((work, map_work));
    }
    assert!(
        samples[3].0 <= samples[0].0 * 2 + 64,
        "ambient ownership scan: {samples:?}"
    );
    assert!(
        samples[3].1 <= samples[0].1 * 4 + 256,
        "ambient index scan: {samples:?}"
    );
}

/// The call needs a fixed range. A gap immediately after its first four-byte cell cannot
/// be filled by any of the growing, disjoint fragments farther into the range.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.1s in the parallel gate"]
fn call_fragment_composition_stops_at_a_fixed_gap() {
    let mut curves = Vec::new();
    for case in ["gap", "joined", "owner", "observations"] {
        let mut samples = Vec::new();
        for count in [4u32, 16, 64, 256] {
            let _session = crate::kernel::VerificationSession::enter();
            let facts = PureFactContext::new();
            let required = memory(0, 1024, false);
            let mut resources =
                ResourceContext::new_with_equalities(&facts).unchecked_with_fact(memory(
                    0,
                    if case == "owner" {
                        1024
                    } else if case == "joined" {
                        512
                    } else {
                        1
                    },
                    true,
                ));
            if case == "joined" {
                resources = resources.unchecked_with_fact(memory(512, 1024, true));
            }
            for index in 0..count {
                let start = if matches!(case, "joined" | "owner") {
                    2048
                } else {
                    100
                } + 2 * index;
                resources =
                    resources.unchecked_with_fact(memory(start, start + 1, case != "observations"));
            }
            resources.admit_memory_input(&facts);
            let (ledger, caller, callee) = participants();
            let requirements = [checked(required.clone())];
            let bindings = BorrowBindings::default();
            let original_len = resources.facts().len();
            let mut queries = Vec::new();
            for _ in 0..3 {
                let ((consumed, consume_work), consume_maps) =
                    crate::persistent::measure_persistent_work(|| {
                        crate::instrumentation::measure_deterministic_work(|| {
                            resources
                                .clone()
                                .without_fact_incrementally(&memory(0, 1024, true), &facts)
                        })
                    });
                assert_eq!(
                    consumed.is_some(),
                    matches!(case, "owner" | "joined"),
                    "{case}/{count}"
                );
                let ((plan, call_work), call_maps) =
                    crate::persistent::measure_persistent_work(|| {
                        crate::instrumentation::measure_deterministic_work(|| {
                            plan_stable_view_transfer_with_bindings(
                                &resources,
                                &requirements,
                                &facts,
                                &ledger,
                                caller,
                                callee,
                                &bindings,
                            )
                        })
                    });
                assert_eq!(plan.is_ok(), case == "owner", "{case}/{count}: {plan:?}");
                if let Ok(plan) = plan {
                    assert!(plan.callee_resources.satisfies_fact(&required, &facts));
                }
                assert_eq!(resources.facts().len(), original_len);
                assert!(resources.contains_exact_representation(&memory(
                    0,
                    if case == "owner" {
                        1024
                    } else if case == "joined" {
                        512
                    } else {
                        1
                    },
                    true
                )));
                queries.push((call_work, call_maps, consume_work, consume_maps));
            }
            samples.push((count, queries));
        }
        eprintln!("fragment {case} (count; call work/maps, consumption work/maps): {samples:?}");
        curves.push((case, samples));
    }
    // Check semantics for every size and control before checking the cost curves.
    for (case, samples) in &curves {
        assert!(
            samples[3]
                .1
                .iter()
                .zip(&samples[0].1)
                .all(|(large, small)| {
                    large.0 <= small.0 + 64
                        && large.1 <= small.1 * 3 + 256
                        && large.2 <= small.2 + 64
                        && large.3 <= small.3 * 3 + 256
                }),
            "fragment composition walks rejected candidates ({case}): {samples:?}"
        );
    }
}

#[test]
fn cache_protection_does_not_enumerate_overlapping_borrows() {
    let mut samples = Vec::new();
    for count in [4, 16, 64] {
        let (mut ledger, holder, _) = participants();
        let view = memory(0, 8, false);
        let resources = ResourceContext::new().unchecked_with_fact(view.clone());
        let support = resources.occurrences_for_fact(&view)[0];
        for _ in 0..count {
            let opening = ledger
                .borrowed_contract_input(holder, support, view.clone(), None)
                .unwrap();
            ledger = ledger.apply(&opening.transition).unwrap();
        }
        let (protected, work) = crate::instrumentation::measure_deterministic_work(|| {
            ledger.has_indexed_memory_overlap(memory(2, 4, false).memory_range().unwrap())
        });
        assert!(protected);
        samples.push((count, work));
    }
    assert!(
        samples.iter().all(|(_, work)| *work == samples[0].1),
        "cache protection enumerated a borrow bucket: {samples:?}"
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn write_barrier_does_not_enumerate_overlapping_borrows() {
    for (name, start, end, blocked) in [
        ("inside", 2, 4, true),
        ("covering", 0, 16, true),
        ("adjacent", 8, 10, false),
    ] {
        let mut samples = Vec::new();
        let mut diagnostic_samples = Vec::new();
        for count in [4, 16, 64, 256] {
            let (mut ledger, holder, _) = participants();
            let view = memory(0, 8, false);
            let resources = ResourceContext::new().unchecked_with_fact(view.clone());
            let support = resources.occurrences_for_fact(&view)[0];
            let mut first = None;
            for _ in 0..count {
                let opening = ledger
                    .borrowed_contract_input(holder, support, view.clone(), None)
                    .unwrap();
                first.get_or_insert(opening.borrow);
                ledger = ledger.apply(&opening.transition).unwrap();
            }
            let query = memory(start, end, false);
            let assumptions = PureFactContext::new();
            for repeat in 0..3 {
                let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
                    ledger.permits_memory_access_with_assumptions(
                        query.memory_range().unwrap(),
                        &assumptions,
                    )
                });
                assert_eq!(
                    result,
                    if blocked {
                        Err(BorrowRefusal::ActiveDependency)
                    } else {
                        Ok(())
                    }
                );
                samples.push((count, repeat, work));
                let (diagnostic, diagnostic_work) =
                    crate::instrumentation::measure_deterministic_work(|| {
                        ledger.memory_access_refusal(
                            query.memory_range().unwrap(),
                            &assumptions,
                            BorrowRefusalOperation::MemoryAccess,
                        )
                    });
                assert_eq!(
                    diagnostic.as_ref().map(|d| d.category()),
                    blocked.then_some(BorrowRefusalCategory::ActiveDependency)
                );
                assert_eq!(
                    diagnostic.map(|d| d.subject().borrow_id()),
                    blocked.then(|| first.map(|borrow| (borrow.arena, borrow.ordinal)))
                );
                diagnostic_samples.push((count, repeat, diagnostic_work));
            }
        }
        eprintln!("{name}: checking {samples:?}; diagnostics {diagnostic_samples:?}");
        assert!(
            diagnostic_samples
                .iter()
                .all(|(_, _, work)| *work <= diagnostic_samples[0].2 + 4),
            "{name}: diagnosing one write must not enumerate matches: {diagnostic_samples:?}"
        );
        assert!(samples[0].2 > 0, "{name}: no work measured");
        assert!(
            samples.iter().all(|(_, _, work)| *work <= samples[0].2 + 4),
            "{name}: one write must not enumerate all matching borrows: {samples:?}"
        );
    }
}

#[test]
fn writes_without_active_memory_borrows_do_not_walk_pointer_aliases() {
    for mode in ["empty", "token", "ended_memory"] {
        let (mut ledger, owner, reader) = participants();
        if mode != "empty" {
            let fact = if mode == "token" {
                owned("token")
            } else {
                memory(0, 8, true)
            };
            let opening = lend_test(&ledger, owner, reader, fact);
            ledger = ledger.apply(&opening.transition).unwrap();
            if mode == "ended_memory" {
                let returned = ledger.transfer(opening.root_share, reader, owner).unwrap();
                ledger = ledger.apply(&returned).unwrap();
                let ended = ledger.end(opening.scope, owner).unwrap();
                ledger = ledger.apply(&ended).unwrap();
            }
        }
        assert!(!ledger.has_active_memory_borrows());
        assert!(ledger.invariant_holds());
        for symbolic_bound in [false, true] {
            let mut samples = Vec::new();
            for count in [4, 16, 64, 256] {
                let base = Address::symbolic(Variable(980_000));
                let mut facts = PureFactContext::new();
                for index in 0..count {
                    facts = facts.assume_condition_field(
                        StoredConditionTerm::address_equal(
                            &base.clone(),
                            &Address::symbolic(Variable(980_001 + index as u64)),
                        ),
                        true,
                    );
                }
                let end = if symbolic_bound {
                    t::int32_variable(981_000)
                } else {
                    t::int32_literal(1)
                };
                let range = t::int32_range(base, t::int32_literal(0), end);
                for repeat in 0..3 {
                    let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
                        ledger.permits_memory_access_with_assumptions(&range, &facts)
                    });
                    assert_eq!(result, Ok(()));
                    let (report, diagnostic_work) =
                        crate::instrumentation::measure_deterministic_work(|| {
                            ledger.memory_access_refusal(
                                &range,
                                &facts,
                                BorrowRefusalOperation::MemoryAccess,
                            )
                        });
                    assert!(report.is_none());
                    samples.push((count, repeat, work, diagnostic_work));
                }
            }
            eprintln!("{mode}, symbolic bounds {symbolic_bound}: {samples:?}");
            assert!(
                samples
                    .iter()
                    .all(|(_, _, work, diagnostic_work)| *work == 0 && *diagnostic_work == 0),
                "{mode}, symbolic bounds {symbolic_bound}: no memory borrows must mean no alias candidates: {samples:?}"
            );
        }
    }
}

#[test]
fn borrow_access_requirement_is_retained_and_branch_local() {
    let mut samples = Vec::new();
    for count in [4, 16, 64, 256] {
        let (mut ledger, holder, _) = participants();
        let owned = memory(0, 8, true);
        let query = memory(16, 20, false);
        let query = query.memory_range().unwrap();
        let recursive = ResourceFact::own_composite("list".into(), vec![]);
        let empty = ledger.clone();
        let mut last = None;
        for _ in 0..count {
            let opening = lend_test(&ledger, holder, holder, owned.clone());
            ledger = ledger.apply(&opening.transition).unwrap();
            last = Some(opening);
        }
        let (requirement, work) = crate::instrumentation::measure_deterministic_work(|| {
            ledger.memory_access_requirement(query).unwrap()
        });
        let (resource_requirement, resource_work) =
            crate::instrumentation::measure_deterministic_work(|| {
                ledger
                    .resource_access_requirement(recursive.resource())
                    .unwrap()
            });
        let crate::kernel::Proposition::ResourceSeparate { right, .. } = &requirement else {
            panic!("a write requires separation from the live borrow footprint");
        };
        assert_eq!(
            resource_requirement,
            crate::kernel::Proposition::ResourceSeparate {
                left: Box::new(recursive.resource().clone()),
                right: right.clone(),
            }
        );
        let last = last.unwrap();
        let (child, close_work) = crate::instrumentation::measure_deterministic_work(|| {
            ledger
                .apply(&ledger.end(last.scope, holder).unwrap())
                .unwrap()
        });
        assert_ne!(
            child.memory_access_requirement(query),
            Some(requirement.clone())
        );
        assert_eq!(ledger.memory_access_requirement(query), Some(requirement));
        assert_eq!(empty.memory_access_requirement(query), None);
        samples.push((count, work, resource_work, close_work));
    }
    eprintln!("retained borrow requirements (borrows, range, resource, close): {samples:?}");
    for sample in &samples {
        assert_eq!(sample.1, samples[0].1);
        assert_eq!(sample.2, samples[0].2);
        assert!(sample.3 <= samples[0].3 + 32);
    }
}

#[test]
fn returned_view_recovery_retains_the_constructed_frame_as_aliases_and_owners_grow() {
    for aliases in [false, true] {
        let mut samples = Vec::new();
        for count in [4_u32, 16, 64] {
            let _session = crate::kernel::VerificationSession::enter();
            let mut assumptions = PureFactContext::new();
            let owner = memory(0, 8, true);
            let base = owner.memory_own_range().unwrap().base().clone();
            let mut resources = ResourceContext::new_with_equalities(&assumptions)
                .unchecked_with_fact(owner.clone());
            for index in 0..count {
                if aliases {
                    assumptions = assumptions.assume_condition_field(
                        StoredConditionTerm::address_equal(
                            &base.clone(),
                            &Address::symbolic(Variable(8_799_000 + u64::from(index))),
                        ),
                        true,
                    );
                } else {
                    resources =
                        resources.unchecked_with_fact(memory(32 + index * 8, 36 + index * 8, true));
                }
            }
            let (ledger, caller, callee) = participants();
            let plan = plan_stable_view_transfer(
                &resources,
                &[checked(memory(0, 8, false))],
                &assumptions,
                &ledger,
                caller,
                callee,
            )
            .unwrap();
            let (output, emitted) = plan
                .caller_resources_after_requirements
                .clone()
                .unchecked_with_facts_and_occurrences([memory(8, 12, true)]);
            let boundary =
                crate::kernel::functions::EscrowRecoveryBoundary::from_raw_outputs(emitted);
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                let recovery = plan
                    .recover_returned_views(output, &boundary, &assumptions, &BTreeMap::new(), &[])
                    .unwrap();
                assert!(recovery.resources.contains_exact_representation(&owner));
                assert!(
                    recovery
                        .resources
                        .contains_exact_representation(&memory(8, 12, true))
                );
            });
            samples.push(work);
        }
        eprintln!("returned escrow aliases={aliases}: {samples:?}");
        assert!(
            samples.iter().all(|work| *work <= samples[0] + 32),
            "{aliases}: {samples:?}"
        );
    }
}

#[test]
fn escrow_restoration_ignores_unrelated_frame_owners() {
    let mut samples = Vec::new();
    for count in [4usize, 16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let facts = PureFactContext::new();
        let owner = memory(0, 8, true);
        let mut resources =
            ResourceContext::new_with_equalities(&facts).unchecked_with_fact(owner.clone());
        let source = resources
            .unique_owned_occurrence_for_fact(&owner)
            .unwrap()
            .0;
        for index in 0..count {
            resources = resources.unchecked_with_fact(ResourceFact::own_memory(
                crate::kernel::test_terms::int32_literal_range(
                    Address::symbolic(Variable(9_870_000 + index as u64)),
                    0,
                    8,
                ),
            ));
        }
        let (ledger, caller, callee) = participants();
        let plan = plan_stable_view_transfer(
            &resources,
            &[checked(memory(0, 8, false))],
            &facts,
            &ledger,
            caller,
            callee,
        )
        .unwrap();
        let frame = plan.caller_resources_after_requirements.clone();
        let ((returned, work), maps) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                let recovery = plan
                    .recover_stable_views(&facts, &BTreeMap::new(), &[])
                    .unwrap();
                recovery
                    .restore_returned_escrows(
                        frame,
                        &crate::kernel::functions::EscrowRecoveryBoundary::default(),
                        &facts,
                    )
                    .unwrap()
                    .0
            })
        });
        assert_eq!(returned.owned_fact_for_occurrence(source), Some(&owner));
        samples.push((work, maps));
    }
    assert!(
        samples
            .iter()
            .all(|(work, maps)| *work <= samples[0].0 + 64 && *maps <= samples[0].1 * 3 + 256),
        "escrow restoration scanned unrelated state: {samples:?}"
    );
}

#[test]
fn a_held_composite_lends_its_view_children_together() {
    let mut samples = Vec::new();
    for count in [16_u32, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let assumptions = PureFactContext::new();
        let (ledger, caller, callee) = participants();
        let root = ResourceFact::View(owned("collection").resource().clone());
        let head = composite("element_view", true);
        let cell = memory(0, 4, false);
        let value = composite("payload", false);
        let resources = ResourceContext::new()
            .unchecked_with_facts([root.clone(), head.clone()])
            .unchecked_with_facts((0..count).map(|i| memory(8 + 8 * i, 12 + 8 * i, true)));
        let root_occurrence = resources.occurrences_for_fact(&root)[0];
        let (support, _) = resources.unique_owned_occurrence_for_fact(&head).unwrap();
        let opening = ledger
            .borrowed_contract_input(caller, root_occurrence, root.clone(), None)
            .unwrap();
        let ledger = ledger.apply(&opening.transition).unwrap();
        let binding = BorrowBinding {
            borrow: opening.borrow,
            scope: opening.scope,
            share: opening.root_share,
            support: root_occurrence,
            viewed: root,
            hold: None,
        };
        let (ledger, hold) = ledger.hold(&binding, caller).unwrap();
        let bindings = BorrowBindings::default()
            .with_inserted(root_occurrence, binding.clone())
            .with_inserted(
                support,
                BorrowBinding {
                    hold: Some(hold),
                    ..binding
                },
            );
        // The cell is still cached. The nested value must come from the
        // checked expansion of that same held head.
        let resources = resources.unchecked_with_supported_facts_from_occurrence(
            support,
            &head,
            [cell.clone()],
        );
        let backing = CompositeBorrowBacking::from_checked_expansion(
            support,
            head,
            vec![cell.clone(), value.clone()],
        )
        .unwrap();
        let backings = BTreeMap::from([(support, backing)]);
        let published = resources.occurrences_for_fact(&cell)[0];
        let requirements = [checked(cell.clone()), checked(value.clone())];
        let (plan, work) = crate::instrumentation::measure_deterministic_work(|| {
            plan_stable_view_transfer_with_bindings_and_composites(
                &resources,
                &requirements,
                &assumptions,
                &ledger,
                caller,
                callee,
                &bindings,
                &backings,
            )
            .unwrap()
        });
        let [slot, payload] = plan.stable_views() else {
            panic!("two views")
        };
        assert_eq!(slot.borrow, payload.borrow);
        assert_eq!(slot.support, support);
        assert_eq!(payload.support, support);
        let recovery = plan
            .recover_stable_views(&assumptions, &BTreeMap::new(), &[])
            .unwrap();
        let (restored, restore_work) = crate::instrumentation::measure_deterministic_work(|| {
            recovery
                .resources
                .with_recovered_held_views(&resources, support)
        });
        assert_eq!(restored.view_fact_for_occurrence(published), Some(&cell));
        assert!(!restored.contains_exact_representation(&value));
        let released = restored
            .without_exact_representation_for_occurrence(support)
            .unwrap();
        assert!(released.view_fact_for_occurrence(published).is_none());
        samples.push(work + restore_work);
    }
    assert!(samples.iter().all(|n| *n <= samples[0] + 32), "{samples:?}");
}

/// Separation of a held head's body from the caller's other owners is one
/// lookup of its occurrence, however many owners there are and even when no
/// boundary query could decide it.
#[test]
fn a_held_head_is_lent_beside_symbolic_owners_without_a_boundary_check() {
    let mut samples = Vec::new();
    for count in [4_u32, 16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let assumptions = PureFactContext::new();
        let (ledger, caller, callee) = participants();
        let head = composite("cell", true);
        let symbolic = |index: u32| {
            ResourceFact::own_memory(crate::kernel::test_terms::int32_literal_range(
                Address::symbolic(crate::kernel::Variable(9_100_000 + u64::from(index))),
                0,
                4,
            ))
        };
        let resources = ResourceContext::new()
            .unchecked_with_fact(head.clone())
            .unchecked_with_facts((1..=count).map(symbolic));
        let (support, _) = resources.unique_owned_occurrence_for_fact(&head).unwrap();
        let requirements = [checked(composite("cell", false))];
        let backing =
            CompositeBorrowBacking::from_checked_expansion(support, head, vec![symbolic(0)])
                .unwrap();
        let lend = |backing: CompositeBorrowBacking| {
            plan_stable_view_transfer_with_bindings_and_composites(
                &resources,
                &requirements,
                &assumptions,
                &ledger,
                caller,
                callee,
                &BorrowBindings::default(),
                &BTreeMap::from([(support, backing)]),
            )
        };
        assert!(matches!(
            lend(backing.clone()),
            Err(StableViewPlanError::UnestablishedOwnedBoundary(_))
        ));
        let (plan, work) = crate::instrumentation::measure_deterministic_work(|| {
            lend(backing.held_in(&resources))
        });
        assert_eq!(plan.unwrap().stable_views().len(), 1);
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 32),
        "{samples:?}"
    );
}

#[test]
fn composite_lending_checks_only_the_selected_frontier() {
    for conflicting in [false, true] {
        let mut samples = Vec::new();
        for count in [4_u32, 16, 64] {
            let _session = crate::kernel::VerificationSession::enter();
            let assumptions = PureFactContext::new();
            let (ledger, caller, callee) = participants();
            let head = composite("cell", true);
            let owned = if conflicting {
                memory(0, 1, true)
            } else {
                memory(4, 8, true)
            };
            let mut resources =
                ResourceContext::new().unchecked_with_facts([head.clone(), owned.clone()]);
            for index in 0..count {
                resources =
                    resources.unchecked_with_fact(memory(16 + index * 8, 20 + index * 8, true));
            }
            let (support, _) = resources.unique_owned_occurrence_for_fact(&head).unwrap();
            let backing = CompositeBorrowBacking::from_checked_expansion(
                support,
                head,
                vec![memory(0, 4, true)],
            )
            .unwrap();
            let backings = BTreeMap::from([(support, backing)]);
            let requirements = [
                CheckedResourceFact {
                    role: ResourceTransferRole::Consume,
                    ..checked(owned.clone())
                },
                checked(composite("cell", false)),
            ];
            let (plan, work) = crate::instrumentation::measure_deterministic_work(|| {
                plan_stable_view_transfer_with_bindings_and_composites(
                    &resources,
                    &requirements,
                    &assumptions,
                    &ledger,
                    caller,
                    callee,
                    &BorrowBindings::default(),
                    &backings,
                )
            });
            if conflicting {
                assert!(matches!(
                    plan,
                    Err(StableViewPlanError::ConflictingRequirement(_))
                ));
            } else {
                assert_eq!(plan.unwrap().stable_views().len(), 1);
            }
            samples.push(work);
        }
        assert!(
            samples.iter().all(|work| *work <= samples[0] + 32),
            "conflicting={conflicting}: {samples:?}"
        );
    }
}

#[test]
fn releasing_one_produced_view_ignores_unrelated_resources() {
    let mut samples = Vec::new();
    for size in [4, 16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let assumptions = PureFactContext::new();
        let owner = memory(0, 8, true);
        let view = memory(0, 8, false);
        let (ledger, caller, callee) = participants();
        let plan = plan_stable_view_transfer(
            &ResourceContext::new().unchecked_with_fact(owner.clone()),
            &[checked(view.clone())],
            &assumptions,
            &ledger,
            caller,
            callee,
        )
        .unwrap();
        let (resources, inserted) =
            ResourceContext::new().unchecked_with_facts_and_occurrences([view.clone()]);
        let occurrence = inserted[0].1;
        let escaping = BTreeMap::from([(
            plan.stable_views()[0].borrow,
            vec![EscapingBorrow {
                head: view.clone(),
                occurrence,
                root_permission: view.clone(),
            }],
        )]);
        let recovery = plan
            .recover_stable_views(&assumptions, &escaping, &[])
            .unwrap();
        let resources = resources
            .with_borrow_dependency(occurrence, recovery.escaped_holds[0].binding.clone())
            .unchecked_with_facts(
                (0..size).map(|extra| owned(&format!("unrelated-release-{extra}"))),
            );
        let state = ExecutionState::new()
            .with_resource_context(resources)
            .with_borrow_participant(Some(caller))
            .with_borrow_ledger(Some(recovery.ledger));
        let (restored, work) = crate::instrumentation::measure_deterministic_work(|| {
            state.release_produced_view(&view, &assumptions)
        });
        let restored = restored.unwrap();
        assert!(restored.resources().contains_exact_representation(&owner));
        assert!(!restored.resources().contains_exact_representation(&view));
        assert!(
            !restored
                .borrow_ledger()
                .unwrap()
                .has_active_memory_borrows()
        );
        samples.push(work);
    }
    crate::instrumentation::assert_constant_work(&samples);
}

#[test]
fn releasing_one_produced_view_ignores_other_pieces_sharing_its_hold() {
    let mut samples = Vec::new();
    for size in [4, 16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let assumptions = PureFactContext::new();
        let owner = memory(0, size, true);
        let whole = memory(0, size, false);
        let (ledger, caller, callee) = participants();
        let plan = plan_stable_view_transfer(
            &ResourceContext::new().unchecked_with_fact(owner.clone()),
            &[checked(whole.clone())],
            &assumptions,
            &ledger,
            caller,
            callee,
        )
        .unwrap();
        let view = memory(0, 1, false);
        let (mut resources, pieces) = ResourceContext::new().unchecked_with_facts_and_occurrences(
            (0..size).map(|start| memory(start, start + 1, false)),
        );
        let escaping = BTreeMap::from([(
            plan.stable_views()[0].borrow,
            vec![EscapingBorrow {
                head: view.clone(),
                occurrence: pieces[0].1,
                root_permission: whole,
            }],
        )]);
        let recovery = plan
            .recover_stable_views(&assumptions, &escaping, &[])
            .unwrap();
        for (viewed, occurrence) in pieces {
            resources = resources.with_borrow_dependency(
                occurrence,
                BorrowBinding {
                    viewed,
                    ..recovery.escaped_holds[0].binding.clone()
                },
            );
        }
        let state = ExecutionState::new()
            .with_resource_context(resources)
            .with_borrow_participant(Some(caller))
            .with_borrow_ledger(Some(recovery.ledger));
        let (released, work) = crate::instrumentation::measure_deterministic_work(|| {
            state.release_produced_view(&view, &assumptions)
        });
        let released = released.unwrap();
        assert!(!released.resources().contains_exact_representation(&view));
        assert!(
            released
                .resources()
                .contains_exact_representation(&memory(1, 2, false))
        );
        assert!(!released.resources().contains_exact_representation(&owner));
        assert_eq!(released.borrow_ledger(), state.borrow_ledger());
        assert!(state.resources().contains_exact_representation(&view));
        samples.push(work);
    }
    crate::instrumentation::assert_constant_work(&samples);
}

#[test]
fn consuming_a_borrowing_composite_ignores_unrelated_resources() {
    let mut samples = Vec::new();
    for size in [4, 16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let assumptions = PureFactContext::new();
        let owner = memory(0, 8, true);
        let view = memory(0, 8, false);
        let (ledger, caller, callee) = participants();
        let plan = plan_stable_view_transfer(
            &ResourceContext::new().unchecked_with_fact(owner.clone()),
            &[checked(view.clone())],
            &assumptions,
            &ledger,
            caller,
            callee,
        )
        .unwrap();
        let head = owned("cursor");
        let (_, occurrences) =
            ResourceContext::new().unchecked_with_facts_and_occurrences([head.clone()]);
        let escaping = BTreeMap::from([(
            plan.stable_views()[0].borrow,
            vec![EscapingBorrow {
                head,
                occurrence: occurrences[0].1,
                root_permission: view,
            }],
        )]);
        let recovery = plan
            .recover_stable_views(&assumptions, &escaping, &[])
            .unwrap();
        let consumed = &recovery.escaped_holds[0].binding;
        let resources = recovery.resources.unchecked_with_facts(
            (0..size).map(|extra| owned(&format!("unrelated-cursor-{extra}"))),
        );
        let next = plan_stable_view_transfer(
            &resources,
            &[],
            &assumptions,
            &recovery.ledger,
            caller,
            recovery.ledger.fresh_participant().unwrap(),
        )
        .unwrap();
        let (recovered, work) = crate::instrumentation::measure_deterministic_work(|| {
            next.recover_stable_views(
                &assumptions,
                &BTreeMap::new(),
                std::slice::from_ref(consumed),
            )
        });
        let recovered = recovered.unwrap();
        assert!(recovered.resources.contains_exact_representation(&owner));
        assert!(!recovered.ledger.has_active_memory_borrows());
        samples.push(work);
    }
    crate::instrumentation::assert_constant_work(&samples);
}

#[test]
fn folding_a_held_view_ignores_equal_owner_observations() {
    let mut samples = Vec::new();
    for size in [4, 16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let assumptions = PureFactContext::new();
        let view = memory(0, 8, false);
        let owner = memory(0, 8, true);
        let (ledger, caller, callee) = participants();
        let plan = plan_stable_view_transfer(
            &ResourceContext::new().unchecked_with_fact(owner),
            &[checked(view.clone())],
            &assumptions,
            &ledger,
            caller,
            callee,
        )
        .unwrap();
        let (mut resources, inserted) =
            ResourceContext::new().unchecked_with_facts_and_occurrences([view.clone()]);
        let occurrence = inserted[0].1;
        let escaping = BTreeMap::from([(
            plan.stable_views()[0].borrow,
            vec![EscapingBorrow {
                head: view.clone(),
                occurrence,
                root_permission: view.clone(),
            }],
        )]);
        let recovery = plan
            .recover_stable_views(&assumptions, &escaping, &[])
            .unwrap();
        for extra in 0..size {
            let cursor = owned(&format!("observed-cursor-{extra}"));
            resources = resources
                .unchecked_with_fact(cursor.clone())
                .unchecked_with_supported_facts(&cursor, [view.clone()]);
        }
        let binding = &recovery.escaped_holds[0].binding;
        let state = ExecutionState::new()
            .with_resource_context_and_borrow_dependencies(
                resources,
                [(occurrence, binding.clone())],
            )
            .with_borrow_participant(Some(caller))
            .with_borrow_ledger(Some(recovery.ledger));
        let (selected, work) = crate::instrumentation::measure_deterministic_work(|| {
            state.fold_view_dependency(&view, &assumptions)
        });
        assert_eq!(selected.unwrap(), Some((Some(occurrence), binding.clone())));
        samples.push(work);
    }
    crate::instrumentation::assert_constant_work(&samples);
}

/// Whether the live borrows protect only what the holder views is answered
/// from what changed since the last yes, and a view given up, one that became
/// an owner, or a borrow of memory not held as a view turns it into a no.
#[test]
fn protected_views_are_asked_again_only_where_something_changed() {
    let mut samples = Vec::new();
    for count in [4u32, 16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let (mut ledger, owner, reader) = participants();
        let lend = |ledger: &BorrowLedger, start: u32| {
            let opening = lend_test(ledger, owner, reader, memory(start, start + 4, true));
            ledger.apply(&opening.transition).unwrap()
        };
        for index in 0..count {
            ledger = lend(&ledger, 4 * index);
        }
        let view = |index: u32| memory(4 * index, 4 * index + 4, false);
        let held = ResourceContext::new().unchecked_with_facts((0..count).map(view));
        assert!(ledger.protects_only_views_of(&held));
        let ask = |ledger: &BorrowLedger, resources: &ResourceContext| {
            crate::instrumentation::measure_deterministic_work(|| {
                ledger.protects_only_views_of(resources)
            })
        };
        let (same, repeated) = ask(&ledger, &held);
        let more = held.clone().unchecked_with_fact(view(count));
        let borrowed = lend(&ledger, 4 * count);
        let (known, one_more) = ask(&borrowed, &more);
        assert!(same && known);
        assert!(!ask(&lend(&borrowed, 4 * count + 4), &more).0);
        let fewer = ResourceContext::new()
            .unchecked_with_facts((0..=count).filter(|index| *index != 1).map(view));
        assert!(!ask(&borrowed, &fewer).0);
        assert!(ask(&borrowed, &more).0);
        let owned = more.unchecked_with_fact(memory(4, 8, true));
        assert!(!ask(&borrowed, &owned).0);
        samples.push((repeated, one_more));
    }
    assert!(
        samples
            .iter()
            .all(|&(repeated, one_more)| repeated == samples[0].0 && one_more <= samples[0].1 + 16),
        "{samples:?}"
    );
}

#[test]
fn loop_borrows_compare_only_completed_changes() {
    let mut samples = Vec::new();
    for n in [8, 32, 128, 512] {
        let (mut head, owner, reader) = participants();
        for index in 0..n {
            let fact = owned(&format!("live-{index}"));
            let opening = head.lend(owner, reader, backing(&fact), fact).unwrap();
            head = head.apply(&opening.transition).unwrap();
        }
        let root = ResourceFact::View(owned("collection").resource().clone());
        let support = backing(&owned("collection"));
        let opening = head
            .borrowed_contract_input(owner, support, root.clone(), None)
            .unwrap();
        let head = head.apply(&opening.transition).unwrap();
        let binding = BorrowBinding {
            borrow: opening.borrow,
            scope: opening.scope,
            share: opening.root_share,
            support,
            viewed: root,
            hold: None,
        };
        let mut next = head.clone();
        for index in 0..n {
            let (held, hold) = next.hold(&binding, owner).unwrap();
            assert!(!held.returns_loop_authority(&head));
            next = held.release(hold, owner).unwrap();
            if index == 0 || index + 1 == n {
                let (valid, work) = crate::persistent::measure_persistent_work(|| {
                    next.returns_loop_authority(&head)
                });
                assert!(valid);
                assert_ne!(next, head);
                samples.push((n, index, work));
            }
        }
    }
    assert!(
        samples[6].2 <= 4 * samples[0].2 + 64,
        "ambient scan: {samples:?}"
    );
    for pair in samples[1..].windows(3).step_by(2) {
        assert!(pair[2].2 <= 6 * pair[0].2 + 64, "pass cost: {samples:?}");
    }
}

/// Two elements in no known order are borrowed from the owner held before the
/// call, by their stated separation. Neither other owners nor the separations
/// of other elements of the same array are visited.
#[test]
fn unordered_elements_are_lent_without_reading_unrelated_owners_or_separations() {
    let element = |index: u64| {
        ResourceFact::own_memory(t::int32_literal_range(
            Address::new("buffer".into(), t::scale_int32(t::int32_variable(index), 4)),
            0,
            1,
        ))
    };
    let separate = |left: &ResourceFact, right: &ResourceFact| Proposition::ResourceSeparate {
        left: Box::new(left.resource().clone()),
        right: Box::new(right.resource().clone()),
    };
    let measure = |owners: u64, separations: u64, last_is_viewed: bool| {
        let _session = crate::kernel::VerificationSession::enter();
        let mut assumptions = PureFactContext::new();
        let requirements = [element(82_000), element(82_001), element(82_002)];
        for index in 82_000..82_003 {
            let index = t::int32_variable(index);
            for bound in [
                t::root_condition::signed_less_equal(t::int32_literal(0), index.clone()),
                t::root_condition::signed_less_equal(index, t::int32_literal(63)),
            ] {
                assumptions = assumptions.assume_condition_field(bound, true);
            }
        }
        for (left, right) in [(0, 1), (0, 2), (1, 2)] {
            assumptions =
                assumptions.assume_proposition(separate(&requirements[left], &requirements[right]));
        }
        for index in 0..separations {
            assumptions = assumptions
                .assume_proposition(separate(&requirements[0], &element(83_000 + index)));
        }
        let owner = memory(0, 64, true);
        let mut resources =
            ResourceContext::new_with_equalities(&assumptions).unchecked_with_fact(owner.clone());
        for index in 0..owners {
            resources =
                resources.unchecked_with_fact(ResourceFact::own_memory(t::int32_literal_range(
                    Address::new(
                        format!("other{index}").as_str().into(),
                        AddressOffset::constant(0),
                    ),
                    0,
                    4,
                )));
        }
        resources.admit_memory_input(&assumptions);
        let mut requirements = requirements.map(checked);
        if last_is_viewed {
            requirements[2].fact = ResourceFact::View(requirements[2].fact.resource().clone());
        }
        let (ledger, caller, callee) = participants();
        let run = || {
            plan_stable_view_transfer(
                &resources,
                &requirements,
                &assumptions,
                &ledger,
                caller,
                callee,
            )
        };
        // Publish the lazily built indexes the input already owes.
        run().expect("separate elements inside one owner");
        let (plan, work) = crate::instrumentation::measure_deterministic_work(run);
        let plan = plan.unwrap();
        assert_eq!(plan.set_aside_owners.len(), 1);
        assert_eq!(plan.set_aside_owners[0].fact(), &owner);
        assert_eq!(plan.set_aside_owners[0].backs_a_view(), last_is_viewed);
        assert!(
            !plan
                .caller_resources_after_requirements
                .satisfies_fact(&memory(0, 1, false), &assumptions)
        );
        work
    };
    for last_is_viewed in [false, true] {
        let owners = [4, 32, 256].map(|count| measure(count, 0, last_is_viewed));
        let separations = [4, 32, 256].map(|count| measure(0, count, last_is_viewed));
        for curve in [owners, separations] {
            assert!(
                curve[2] <= curve[0] + 32,
                "viewed {last_is_viewed}: {owners:?} {separations:?}"
            );
        }
    }
}

/// The pieces of one owner are read without visiting those of another.
#[test]
fn pieces_of_one_owner_ignore_other_split_owners() {
    let costs = [4u32, 32, 256].map(|others| {
        let _session = crate::kernel::VerificationSession::enter();
        let assumptions = PureFactContext::new();
        let mut resources = ResourceContext::new_with_equalities(&assumptions);
        let owner = |index: u32, start, end| {
            ResourceFact::own_memory(t::int32_literal_range(
                Address::new(
                    format!("block{index}").as_str().into(),
                    AddressOffset::constant(0),
                ),
                start,
                end,
            ))
        };
        for index in 0..=others {
            resources = resources.unchecked_with_fact(owner(index, 0, 8));
        }
        let original = resources.occurrences_for_fact(&owner(0, 0, 8))[0];
        let mut origins = MemorySplitOrigins::default();
        for index in 0..=others {
            let (next, _, next_origins) = resources
                .reserve_owned_memory_fragments_with_origins(
                    &owner(index, 3, 4),
                    &assumptions,
                    &origins,
                )
                .unwrap();
            resources = next;
            origins = next_origins;
        }
        let (pieces, work) = crate::instrumentation::measure_deterministic_work(|| {
            origins.pieces_of(original).collect::<Vec<_>>()
        });
        assert_eq!(pieces.len(), 2);
        assert!(
            pieces
                .iter()
                .all(|piece| origins.origin_of(*piece) == original)
        );
        work
    });
    assert!(costs.iter().all(|cost| *cost == costs[0]), "{costs:?}");
}
