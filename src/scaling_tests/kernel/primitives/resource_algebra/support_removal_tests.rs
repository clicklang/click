// Scaling tests of `src/kernel/primitives/resource_algebra.rs` (module `support_removal_tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

#[test]
fn restoring_an_owners_read_observation_visits_only_the_changed_resources() {
    let range = crate::kernel::test_terms::int32_literal_range(
        Address::new("owner".into(), AddressOffset::constant(0)),
        0,
        1,
    );
    let support = ResourceFact::own_memory(range.clone());
    let view = ResourceFact::view_memory(range);
    let costs = [4, 32, 256].map(|width| {
        let mut frame = ResourceContext::new().unchecked_with_fact(support.clone());
        for i in 0..width {
            frame = frame
                .unchecked_with_fact(ResourceFact::own_token(format!("frame_{i}"), Vec::new()));
        }
        let observed = frame
            .clone()
            .unchecked_with_supported_facts(&support, [view.clone()])
            .with_cached_supported_expansion(&support, vec![support.clone()]);
        assert!(observed.contains_exact_representation(&view));
        assert!(!observed.same_exchange_from(&frame, &frame));
        let (restored, work) = crate::instrumentation::measure_deterministic_work(|| {
            observed.restores_exchange(&frame)
        });
        assert!(restored);
        assert!(!frame.restores_exchange(&observed));
        work
    });
    assert!(
        costs[0] > 0 && costs.iter().all(|cost| *cost == costs[0]),
        "{costs:?}"
    );
}

#[test]
fn frame_exchange_preserves_occurrences_and_does_not_scan_unrelated_frame() {
    let assumptions = PureFactContext::new();
    let before = ResourceFact::own_composite("before".into(), Vec::new());
    let after = ResourceFact::own_composite("after".into(), Vec::new());
    let body = ResourceContext::new().unchecked_with_fact(before.clone());
    let exit = body
        .clone()
        .without_exact_representation(&before)
        .unwrap()
        .unchecked_with_fact(after.clone());
    let occurrence = exit.unique_owned_occurrence_for_fact(&after).unwrap();
    let mut measurements = Vec::new();
    for size in [8, 32, 128] {
        let mut frame = body.clone();
        for index in 0..size {
            frame = frame.unchecked_with_fact(ResourceFact::own_composite(
                format!("frame_{index}"),
                Vec::new(),
            ));
        }
        let (restored, work) = crate::instrumentation::measure_deterministic_work(|| {
            exit.restore_frame_after_exchange(&body, &frame, &assumptions)
                .unwrap()
        });
        assert!(!restored.contains_exact_representation(&before));
        assert_eq!(
            restored.unique_owned_occurrence_for_fact(&after),
            Some(occurrence)
        );
        assert_eq!(restored.facts().len(), size + 1);
        measurements.push(work);
    }
    assert!(
        measurements.iter().all(|work| *work == measurements[0]),
        "{measurements:?}"
    );
}

#[test]
fn constructed_exchange_preserves_support_and_scales_with_delta() {
    let before_fact = ResourceFact::own_composite("before".into(), Vec::new());
    let after_fact = ResourceFact::own_composite("after".into(), Vec::new());
    let view = ResourceFact::view_token("body".into(), Vec::new());
    let before = ResourceContext::new().unchecked_with_fact(before_fact.clone());
    let after = before
        .clone()
        .without_exact_representation(&before_fact)
        .unwrap()
        .unchecked_with_fact(after_fact.clone())
        .unchecked_with_supported_facts(&after_fact, vec![view.clone()])
        .with_cached_supported_expansion(&after_fact, vec![view.clone()]);
    let mut samples = Vec::new();
    for size in [8, 32, 128] {
        let mut frame = before.clone();
        for index in 0..size {
            frame = frame.unchecked_with_fact(ResourceFact::own_composite(
                format!("unrelated_{index}"),
                Vec::new(),
            ));
        }
        let (retained, work) = crate::instrumentation::measure_deterministic_work(|| {
            frame.with_constructed_exchange(&before, &after).unwrap()
        });
        samples.push(work);
        assert_eq!(retained.facts().len(), size + 2);
        assert_eq!(
            retained.unique_owned_occurrence_for_fact(&after_fact),
            after.unique_owned_occurrence_for_fact(&after_fact)
        );
        assert_eq!(
            retained.cached_supported_expansion(&after_fact),
            Some([view.clone()].as_slice())
        );
        let restored = retained.with_constructed_exchange(&after, &before).unwrap();
        assert_eq!(restored.facts().len(), size + 1);
        assert!(restored.contains_exact_representation(&before_fact));
        assert!(!restored.contains_exact_representation(&view));
        assert_eq!(restored.cached_supported_expansion(&after_fact), None);
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 64),
        "{samples:?}"
    );
}

#[test]
fn a_resource_delta_refusal_does_not_walk_the_shared_past() {
    let costs = [4, 16, 64, 256].map(|history| {
        let mut shared = ResourceContext::new();
        for index in 0..history {
            shared = shared
                .unchecked_with_fact(ResourceFact::own_token(format!("past_{index}"), Vec::new()));
        }
        let left = shared
            .clone()
            .unchecked_with_fact(ResourceFact::own_token("left".into(), Vec::new()));
        let right = shared.unchecked_with_fact(ResourceFact::own_token("right".into(), Vec::new()));
        let (changed, cost) =
            crate::instrumentation::measure_deterministic_work(|| right.changed_facts_since(&left));
        assert!(changed.is_none());
        cost
    });
    assert!(costs.iter().all(|cost| *cost == costs[0]), "{costs:?}");
}

#[test]
fn returned_symbolic_cell_rejoins_without_scanning_unrelated_ownership() {
    use crate::kernel::test_terms as t;
    let mut samples = Vec::new();
    for size in [4_u64, 16, 64, 256] {
        let base = Address::symbolic(Variable(987_400));
        let index = t::int32_variable(987_401);
        let middle = t::int32_sum(index.clone(), t::int32_literal(1));
        let end = t::int32_sum(index.clone(), t::int32_literal(2));
        let range =
            |base, start, end| ResourceFact::own_memory(t::int32_width_range(base, start, end, 4));
        let facts = PureFactContext::new()
            .assume_condition_field(
                t::root_condition::signed_less_equal(t::int32_literal(0), index.clone()),
                true,
            )
            .assume_condition_field(
                t::root_condition::signed_less_than(index.clone(), t::int32_literal(100)),
                true,
            );
        let mut resources = ResourceContext::new_with_equalities(&facts);
        for item in 0..size {
            resources = resources.unchecked_with_fact(range(
                Address::symbolic(Variable(988_000 + item)),
                t::int32_literal(0),
                t::int32_literal(2),
            ));
        }
        let cell = range(
            base.offset_by_elements(t::view(&index), 4),
            t::int32_literal(0),
            t::int32_literal(1),
        );
        let remainder = range(base.clone(), middle, end.clone());
        resources = resources
            .unchecked_with_fact(cell.clone())
            .unchecked_with_fact(remainder);
        resources.admit_memory_input(&facts);
        let required = range(base, index, end);
        let (consumed, work) = crate::instrumentation::measure_deterministic_work(|| {
            resources
                .clone()
                .without_fact_incrementally(&required, &facts)
        });
        let consumed = consumed.expect("the returned cell and adjacent residue rejoin");
        assert_eq!(consumed.facts().len(), size as usize);
        // Consumption forks the resource context; the original retains the cell.
        assert!(resources.contains_exact_representation(&cell));
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 64),
        "{samples:?}"
    );
}

/// A call on `a + i` gives back one element between `a[0..i]` and
/// `a[i + 1..n]`. The rejoin selects those two by their edges, however many
/// owners lie elsewhere, over the same array or under other pointers. The same
/// holds when the call named the element over another pointer.
#[test]
fn a_returned_element_rejoins_its_array_without_scanning_other_owners() {
    use crate::kernel::test_terms as t;
    let sample = |unrelated: u64, same_array: u64, renamed: bool| {
        let base = Address::symbolic(Variable(989_400));
        let index = t::int32_variable(989_401);
        let next = t::int32_sum(index.clone(), t::int32_literal(1));
        let length = t::int32_variable(989_402);
        let own =
            |base, start, end| ResourceFact::own_memory(t::int32_width_range(base, start, end, 4));
        let mut facts = PureFactContext::new();
        for (left, right) in [
            (t::int32_literal(0), index.clone()),
            (index.clone(), t::int32_literal(99)),
            (next.clone(), length.clone()),
            (t::int32_literal(0), length.clone()),
            (length.clone(), t::int32_literal(100)),
        ] {
            facts = facts
                .assume_condition_field(t::root_condition::signed_less_equal(left, right), true);
        }
        let mut resources = ResourceContext::new_with_equalities(&facts);
        for item in 0..unrelated {
            resources = resources.unchecked_with_fact(own(
                Address::symbolic(Variable(990_000 + item)),
                t::int32_literal(0),
                t::int32_literal(2),
            ));
        }
        for item in 0..same_array {
            let start = t::int32_variable(995_000 + item);
            let end = t::int32_sum(start.clone(), t::int32_literal(1));
            resources = resources.unchecked_with_fact(own(base.clone(), start, end));
        }
        // The call may have named the element over an equal pointer.
        let named = if renamed {
            Address::symbolic(Variable(989_403))
        } else {
            base.clone()
        };
        let supplier = own(base.clone(), t::int32_literal(0), length.clone());
        let suppliers = BTreeMap::from([(
            named.clone(),
            (
                base.clone(),
                supplier.memory_own_range().expect("a range").clone(),
            ),
        )]);
        let element = own(
            named.offset_by_elements(t::view(&index), 4),
            t::int32_literal(0),
            t::int32_literal(1),
        );
        resources = resources
            .unchecked_with_fact(own(base.clone(), t::int32_literal(0), index))
            .unchecked_with_fact(own(base.clone(), next, length.clone()))
            .unchecked_with_fact(element.clone());
        resources.admit_memory_input(&facts);
        let ((rejoined, separate), work) =
            crate::instrumentation::measure_deterministic_work(|| {
                resources.rejoined_memory_around(
                    &[],
                    &[(element.clone(), supplier.memory_own_range().cloned())],
                    &suppliers,
                    |_| false,
                    &facts,
                )
            });
        assert_eq!(rejoined.facts().len() as u64, unrelated + same_array + 1);
        assert!(
            rejoined.contains_exact_representation(&own(base, t::int32_literal(0), length)),
            "{:?}",
            rejoined.facts()
        );
        // The partition it joined is kept, with the element still apart.
        let separate = separate.expect("a symbolic join returns what it joined");
        assert_eq!(separate.facts().len() as u64, unrelated + same_array + 3);
        assert!(separate.contains_exact_representation(&element));
        work
    };
    for samples in [
        [4, 16, 64, 256].map(|size| sample(size, 0, false)),
        [4, 16, 64, 256].map(|size| sample(0, size, false)),
        [4, 16, 64, 256].map(|size| sample(size, 0, true)),
        [4, 16, 64, 256].map(|size| sample(0, size, true)),
    ] {
        assert!(
            samples.iter().all(|work| *work <= samples[0] + 64),
            "{samples:?}"
        );
    }
}

#[test]
fn shared_pointer_load_footprints_keep_depth_refusal_without_tree_expansion() {
    use crate::kernel::{KernelTerm, KernelTermExport, SharedMachineIntegerTerm as S};
    let mut costs = Vec::new();
    for depth in [8, 16, 32, 65] {
        let _session = crate::kernel::VerificationSession::enter();
        let address = Address::symbolic(Variable(1081401));
        let memory = crate::kernel::intern_memory(
            SymbolicMemory::new().store(address.clone(), crate::kernel::int32(7)),
        );
        let mut root =
            crate::kernel::test_terms::int32_read(ProgramPoint::at(&memory), address.clone());
        for _ in 0..depth {
            root = KernelTerm::machine_binary_shared(
                MachineIntegerType::Int32,
                MachineBinaryOp::Add,
                [root.clone(), root],
            );
        }
        let offset = AddressOffset::int32_scaled(
            S::from_shared(MachineIntegerType::Int32, root).unwrap(),
            4,
        );
        let exports = KernelTermExport::machine_export_count();
        let mut ranges = Vec::new();
        let mut uncertain = false;
        let (_, cost) = crate::instrumentation::measure_deterministic_work(|| {
            collect_memory_load_ranges(&offset.clone(), &mut ranges, &mut uncertain, &mut None)
        });
        assert_eq!(uncertain, depth >= MAX_MEMORY_LOAD_FOOTPRINT_DEPTH);
        if !uncertain {
            assert_eq!(ranges.len(), 1);
            assert_eq!(ranges[0].base(), &address);
            assert_eq!(ranges[0].element_width(), 4);
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        costs.push(cost);
    }
    for pair in costs.windows(2) {
        assert!(pair[1] <= pair[0] * 3 + 10, "{costs:?}");
    }
}

#[test]
fn a_reconstructed_projection_never_searches_for_a_borrow() {
    for width in [16_u32, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let facts = PureFactContext::new();
        let head = |i: u32| {
            ResourceFact::own_composite("projection".into(), vec![crate::kernel::int32(i)])
        };
        let target = head(0);
        let frame = ResourceContext::new()
            .unchecked_with_facts(
                (0..width)
                    .map(|i| ResourceFact::own_composite(format!("unrelated{i}"), Vec::new())),
            )
            .unchecked_with_fact(target.clone());
        let occurrence = frame.unique_owned_occurrence_for_fact(&target).unwrap().0;
        let ambiguous = frame.clone().unchecked_with_facts((1..=width).map(head));
        let duplicated = frame.clone().unchecked_with_fact(target.clone());
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            assert_eq!(
                frame.unique_equal_composite_occurrence(&target, &facts),
                Some(occurrence),
            );
            assert!(
                frame
                    .unique_equal_composite_occurrence(&head(1), &facts)
                    .is_none()
            );
            for context in [&ambiguous, &duplicated] {
                assert!(
                    context
                        .unique_equal_composite_occurrence(&target, &facts)
                        .is_none()
                );
            }
        });
        assert!((4..=64).contains(&work), "width={width}, work={work}");
    }
}
