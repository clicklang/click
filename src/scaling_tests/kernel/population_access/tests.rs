// Scaling tests of `src/kernel/population_access.rs` (module `tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

#[test]
fn selected_scope_work_is_logarithmic_and_close_restores_the_same_root() {
    for size in [8usize, 32, 128, 512] {
        let mut access = PopulationAccess::default();
        for index in 0..size {
            access = access.open(key(index)).unwrap();
        }
        let (next, work) =
            crate::persistent::measure_persistent_work(|| access.open(key(size)).unwrap());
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
        state.population_access = state.population_access.open(key(0)).unwrap();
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
        let state = ExecutionState::new()
            .with_resource_context(resources)
            .open_population_body("population-00000001".into(), ResourceArguments::default())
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

/// An open member is no owner beside its own body, in the partition a state
/// states and in every rewriting of it, however many others are held.
#[test]
fn an_open_member_is_not_separate_from_its_body() {
    let head = |index: usize| Resource::Composite {
        name: format!("population-{index:08}"),
        arguments: ResourceArguments::default(),
    };
    let assumptions = PureFactContext::new();
    let mut samples = Vec::new();
    for size in [16usize, 64, 256, 1024] {
        let state = ExecutionState::new()
            .with_resource_context(
                ResourceContext::new()
                    .unchecked_with_facts((0..size).map(|index| ResourceFact::own(head(index)))),
            )
            .open_population_body("population-00000001".into(), ResourceArguments::default())
            .unwrap();
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            let partition = state.owner_partition();
            let separate = |left, right| {
                assumptions.proves_held_resources_separate(&partition, &head(left), &head(right))
            };
            assert!(separate(2, 3));
            assert!(!separate(1, 2));
            assert!(!separate(3, 1));
            assert!(partition.proves_exact_partition_separation(&head(2), &head(3)));
            assert!(!partition.proves_exact_partition_separation(&head(1), &head(2)));
            assert!(partition.proves_owned_resources_separate(&head(2), &head(3), &assumptions));
            assert!(!partition.proves_owned_resources_separate(&head(1), &head(2), &assumptions));
        });
        samples.push(work);
        assert_ne!(&state.owner_partition(), state.resources());
        let crate::kernel::Proposition::ResourceComposition(renamed) =
            crate::kernel::reasoning::substitute_bitvector_variable_in_proposition(
                &crate::kernel::Proposition::ResourceComposition(state.owner_partition()),
                crate::kernel::Variable(7),
                &crate::kernel::test_terms::int32_literal(1),
            )
        else {
            unreachable!()
        };
        assert!(!renamed.proves_owned_resources_separate(&head(1), &head(2), &assumptions));
        assert!(renamed.proves_owned_resources_separate(&head(2), &head(3), &assumptions));
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 40),
        "{samples:?}"
    );
}
