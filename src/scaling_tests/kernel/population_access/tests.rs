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
