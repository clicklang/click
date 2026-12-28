// Scaling tests of `src/kernel/population_access.rs` (module `tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

#[test]
fn selected_scope_work_is_logarithmic_and_close_restores_the_same_root() {
    for size in [8usize, 32, 128, 512] {
        let mut access = PopulationAccess::default();
        for index in 0..size {
            access = access.open(key(index), None, None).unwrap();
        }
        let (next, work) = crate::persistent::measure_persistent_work(|| {
            access.open(key(size), None, None).unwrap()
        });
        assert!(
            work > 0 && work < 20 * (size.ilog2() as usize + 1),
            "size {size}: {work}"
        );
        let (restored, work) =
            crate::persistent::measure_persistent_work(|| next.close(&key(size)).unwrap());
        assert_eq!(restored, access);
        assert_eq!(work, 0);
    }
}

/// A step that takes no owned composite never visits the open bodies, and
/// one that does asks once per open body whatever else the context holds.
#[test]
fn checking_open_members_ignores_unrelated_resources() {
    let member = |index: usize| {
        let Key::Family(name, arguments) = key(index) else {
            unreachable!()
        };
        ResourceFact::own(Resource::Composite { name, arguments })
    };
    let assumptions = PureFactContext::new();
    let mut samples = Vec::new();
    for unrelated in [8usize, 32, 128, 512] {
        let resources = ResourceContext::new().unchecked_with_facts((0..=unrelated).map(member));
        let mut state = ExecutionState::new().with_resource_context(resources.clone());
        state.population_access = state.population_access.open(key(0), None, None).unwrap();
        let without = |index| {
            resources
                .clone()
                .without_fact_incrementally(&member(index), &assumptions)
                .unwrap()
        };
        let (other_taken, open_taken) = (without(1), without(0));
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(state.keeps_open_members(&resources, &other_taken, &assumptions));
            assert!(!state.keeps_open_members(&resources, &open_taken, &assumptions));
        });
        samples.push(work);
        let ((), untouched) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(state.keeps_open_members(&resources, &resources, &assumptions));
        });
        assert_eq!(untouched, 0);
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 40),
        "{samples:?}"
    );
}

/// Dropping the open member's head asks one question however many unrelated
/// folded owners the frame keeps.
#[test]
fn an_open_member_leaves_the_kept_frame_without_a_scan() {
    let head = |index: usize| {
        ResourceFact::own(Resource::Composite {
            name: format!("population-{index:08}"),
            arguments: ResourceArguments::default(),
        })
    };
    let assumptions = PureFactContext::new();
    let samples = [16, 64, 256, 1024].map(|size| {
        let resources = ResourceContext::new().unchecked_with_facts((0..size).map(head));
        let folded = ExecutionState::new().with_resource_context(resources);
        let state = folded
            .clone()
            .open_population_body(
                "population-00000001".into(),
                ResourceArguments::default(),
                &folded,
                &assumptions,
            )
            .unwrap();
        let (kept, work) = crate::instrumentation::measure_deterministic_work(|| {
            state.owners_kept_outside_open_members(state.resources(), &assumptions)
        });
        assert!(!kept.satisfies_fact(&head(1), &assumptions));
        assert!(kept.satisfies_fact(&head(2), &assumptions));
        assert_eq!(kept.facts().len(), size - 1);
        (size, work)
    });
    assert!(
        samples.iter().all(|(_, work)| *work <= samples[0].1 + 16),
        "{samples:?}"
    );
}

/// Separating an open member's head from what stood beside it asks once per
/// open scope, however many other owners are held, and refuses what came out
/// of its own body.
#[test]
fn an_open_head_is_separate_from_its_siblings_without_a_scan() {
    let head = |index: usize| Resource::Composite {
        name: format!("population-{index:08}"),
        arguments: ResourceArguments::default(),
    };
    let assumptions = PureFactContext::new();
    let samples = [16usize, 64, 256, 1024].map(|size| {
        let mut state = ExecutionState::new().with_resource_context(
            ResourceContext::new()
                .unchecked_with_facts((0..size).map(|index| ResourceFact::own(head(index)))),
        );
        // Each scope exposes one piece, which the next scope opens.
        let mut open = head(0);
        for level in 0..3 {
            let Resource::Composite { name, arguments } = open.clone() else {
                unreachable!()
            };
            let piece = head(size + level);
            let exposed = state
                .resources()
                .clone()
                .unchecked_with_fact(ResourceFact::own(piece.clone()));
            state = state
                .clone()
                .with_resource_context(exposed)
                .open_population_body(name, arguments, &state, &assumptions)
                .unwrap();
            open = piece;
        }
        let separate = |left: usize, right: usize| {
            state.separates_held_members(&assumptions, |resources| {
                resources.proves_exact_partition_separation(&head(left), &head(right))
            })
        };
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(separate(0, 1));
            assert!(separate(size, 1));
            assert!(separate(size + 2, 1));
            for (outer, inner) in [(0, size), (0, size + 2), (size, size + 2)] {
                assert!(!separate(outer, inner));
                assert!(!separate(inner, outer));
            }
        });
        (size, work)
    });
    assert!(
        samples.iter().all(|(_, work)| *work <= samples[0].1 + 200),
        "{samples:?}"
    );
}

/// A step inside an open body publishes the partition without the open head.
/// Observing and assuming it again after one change costs the change, not the
/// owners held beside the body.
#[test]
fn a_step_inside_an_open_body_publishes_its_change_only() {
    let member = |index: usize| {
        let Key::Family(name, arguments) = key(index) else {
            unreachable!()
        };
        ResourceFact::own(Resource::Composite { name, arguments })
    };
    let assumptions = PureFactContext::new();
    let mut samples = Vec::new();
    for size in [8usize, 32, 128, 512] {
        let held = ResourceContext::new().unchecked_with_facts((0..=size).map(member));
        let mut state = ExecutionState::new().with_resource_context(held.clone());
        state.population_access = state.population_access.open(key(0), None, None).unwrap();
        let publish = |state: &ExecutionState, facts: PureFactContext| {
            state
                .observable_facts_assuming_valid(&facts)
                .into_iter()
                .fold(facts.clone(), |facts, fact| facts.assume_proposition(fact))
        };
        let published = publish(&state, assumptions.clone());
        assert!(!published.proves_resource_separate(member(0).resource(), member(1).resource()));
        assert!(published.proves_resource_separate(member(1).resource(), member(2).resource()));
        let changed = state
            .resources()
            .clone()
            .unchecked_with_fact(member(size + 1));
        let next = state.clone().with_resource_context(changed);
        let ((_, persistent), work) = crate::instrumentation::measure_deterministic_work(|| {
            crate::persistent::measure_persistent_work(|| publish(&next, published.clone()))
        });
        samples.push((work, persistent));
    }
    assert!(
        samples
            .iter()
            .all(|(work, persistent)| *work <= 2 * samples[0].0 + 40
                && *persistent <= 4 * samples[0].1 + 40),
        "{samples:?}"
    );
}

/// Opening a member withdraws what its own head published, and closing gives
/// it back. Other owners and their projections are not visited.
#[test]
fn moving_a_members_read_authority_ignores_unrelated_owners() {
    let member = |index: usize| {
        let Key::Family(name, arguments) = key(index) else {
            unreachable!()
        };
        ResourceFact::own(Resource::Composite { name, arguments })
    };
    let cell = |index: usize| {
        crate::kernel::test_terms::int32_literal_range(
            crate::kernel::Address::symbolic(crate::kernel::Variable(index as u64 + 1)),
            0,
            1,
        )
    };
    let assumptions = PureFactContext::new();
    let memory = crate::kernel::SymbolicMemory::new();
    let mut samples = Vec::new();
    for unrelated in [8usize, 32, 128, 512] {
        let mut held = ResourceContext::new().unchecked_with_facts((0..=unrelated).map(member));
        for index in 0..=unrelated {
            held = held.with_projections_of_closed_member(
                &member(index),
                &[ResourceFact::own_memory(cell(index))],
                &memory,
                &assumptions,
            );
        }
        let view = |index| ResourceFact::view_memory(cell(index));
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            let opened = held
                .clone()
                .without_projections_of_opened_member(&member(0), &assumptions);
            assert!(!opened.contains_exact_representation(&view(0)));
            assert!(opened.contains_exact_representation(&view(1)));
            assert!(opened.contains_exact_representation(&member(0)));
            let closed = opened.with_projections_of_closed_member(
                &member(0),
                &[ResourceFact::own_memory(cell(0))],
                &memory,
                &assumptions,
            );
            assert!(closed.contains_exact_representation(&view(0)));
        });
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 40),
        "{samples:?}"
    );
}

/// Two states are compared beside their open members, which costs the open
/// scopes and not the unrelated owners. A body cell only one of them holds is
/// left to the comparison, never supplied by the open member.
#[test]
fn states_are_compared_beside_their_open_members_without_a_scan() {
    let head = |index: usize| {
        ResourceFact::own(Resource::Composite {
            name: format!("population-{index:08}"),
            arguments: ResourceArguments::default(),
        })
    };
    let cell = ResourceFact::own_memory(crate::kernel::MemoryRange::object(
        crate::kernel::Address::symbolic(crate::kernel::Variable(1)),
        crate::kernel::LayoutSize::Bytes(4),
    ));
    let assumptions = PureFactContext::new();
    let samples = [16, 64, 256, 1024].map(|size| {
        let owners = ResourceContext::new().unchecked_with_facts((0..size).map(head));
        let folded = ExecutionState::new()
            .with_resource_context(owners.clone().unchecked_with_fact(cell.clone()));
        let with_cell = folded
            .clone()
            .open_population_body(
                "population-00000001".into(),
                ResourceArguments::default(),
                &folded,
                &assumptions,
            )
            .unwrap();
        let without_cell = with_cell.clone().with_resource_context(owners);
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(with_cell.resources_match_beside_open_members(
                &without_cell,
                &assumptions,
                |held, other| {
                    !held.satisfies_fact(&head(1), &assumptions)
                        && !other.satisfies_fact(&head(1), &assumptions)
                        && held.satisfies_fact(&cell, &assumptions)
                        && !other.satisfies_fact(&cell, &assumptions)
                }
            ));
        });
        work
    });
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 16),
        "{samples:?}"
    );
}

/// A close compares the written name with the innermost scope only.
#[test]
fn a_close_names_the_innermost_member_beside_any_outer_scopes() {
    let assumptions = PureFactContext::new();
    let samples = [16, 64, 256].map(|size| {
        let mut state = ExecutionState::new();
        for index in 0..size {
            state.population_access = state
                .population_access
                .open(key(index), None, None)
                .unwrap();
        }
        let head = |index: usize| {
            ResourceFact::own(Resource::Composite {
                name: format!("population-{index:08}"),
                arguments: ResourceArguments::default(),
            })
        };
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            assert_eq!(
                state.innermost_open_member(&head(size - 1), &assumptions),
                Some(head(size - 1))
            );
            assert_eq!(state.innermost_open_member(&head(0), &assumptions), None);
        });
        work
    });
    assert!(
        samples.iter().all(|work| *work == samples[0]),
        "{samples:?}"
    );
}
