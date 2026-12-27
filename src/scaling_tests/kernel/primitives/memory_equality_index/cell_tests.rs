// Scaling tests of `src/kernel/primitives/memory_equality_index/cell_tests.rs`: deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;
#[cfg(not(feature = "fast-gate"))]
use crate::kernel::{CompareRelation, MachineIntegerType};

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn checked_attachment_is_flat_beside_unrelated_equality_history() {
    for raw_input in [false, true] {
        let mut samples = Vec::new();
        let (base, alias) = (
            Address::symbolic(Variable(867_000)),
            Address::symbolic(Variable(867_001)),
        );
        for size in [8u64, 32, 128, 512] {
            let initial = PureFactContext::new();
            let mut facts = initial.clone();
            for i in 0..size {
                facts = facts.assume_condition_field(
                    crate::kernel::test_terms::root_condition::int32_equal(
                        crate::kernel::test_terms::int32_var(Variable(868_000 + i)),
                        crate::kernel::test_terms::int32_var(Variable(868_001 + i)),
                    ),
                    true,
                );
            }
            facts = facts.assume_condition_field(
                StoredConditionTerm::address_equal(&base.clone(), &alias.clone()),
                true,
            );
            let owner = ResourceFact::own_memory(crate::kernel::test_terms::int32_width_range(
                base.clone(),
                0,
                4,
                1,
            ));
            let (((), work), map_work) = crate::persistent::measure_persistent_work(|| {
                crate::instrumentation::measure_deterministic_work(|| {
                    let (input, additions) = if raw_input {
                        (
                            ResourceContext::new_with_equalities(&facts).unchecked_with_fact(owner),
                            Vec::new(),
                        )
                    } else {
                        (ResourceContext::new_with_equalities(&facts), vec![owner])
                    };
                    if raw_input {
                        // A cold query in an earlier input state must not make
                        // normalization walk the later history.
                        let _ = input.concrete_read_entries(&alias, 4, &initial);
                    }
                    let resources = if raw_input {
                        // Only a scope's admitted input is registered.
                        input.admit_memory_input(&facts);
                        input.normalized(&facts)
                    } else {
                        input
                            .try_compose_into_valid_context_delaying_normalization(
                                additions, &facts,
                            )
                            .unwrap()
                    };
                    assert!(
                        resources
                            .concrete_read_entries(&alias, 4, &facts)
                            .is_some_and(|entries| entries.exact())
                    );
                    assert!(
                        resources
                            .concrete_write_entries(&alias, 4, &facts)
                            .is_some_and(|entries| entries.exact())
                    );
                })
            });
            samples.push((size, work, map_work));
        }
        eprintln!("selected attachment work: {samples:?}");
        assert!(
            samples
                .iter()
                .all(|(_, work, _)| *work <= samples[0].1 + 64),
            "attachment walked equality history: {samples:?}"
        );
        assert!(
            samples.windows(2).all(|pair| pair[1].2 <= pair[0].2 + 256),
            "attachment rebuilt graph state: {samples:?}"
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.7s in the parallel gate"]
fn checked_composition_attaches_only_new_resource_occurrences() {
    let mut samples = Vec::new();
    let base = Address::symbolic(Variable(870_000));
    for size in [16u32, 64, 256, 1024] {
        let facts = PureFactContext::new();
        let (((), work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                let mut resources = ResourceContext::new();
                for i in 0..size {
                    resources = resources
                        .try_compose_into_valid_context_delaying_normalization(
                            [view(&base, i * 8, i * 8 + 4)],
                            &facts,
                        )
                        .unwrap();
                    assert!(
                        resources
                            .concrete_read_entries(&base.offset_by_bytes(i * 8), 4, &facts)
                            .is_some_and(|entries| entries.exact())
                    );
                }
            })
        });
        samples.push((size, work, map_work));
    }
    let ratio = usize::try_from(samples[3].0 / samples[0].0).unwrap();
    assert!(
        samples[3].1 <= samples[0].1 * ratio * 3,
        "composition rescanned old resources: {samples:?}"
    );
    assert!(
        samples[3].2 <= samples[0].2 * ratio * 4,
        "composition rebuilt old indexes: {samples:?}"
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.8s in the parallel gate"]
fn forks_inherit_indexed_candidates_without_input_rescans() {
    let mut samples = Vec::new();
    for size in [16u64, 64, 256, 1024] {
        let at = |id| {
            Address::new(
                AddressBase::ExternalArgument,
                AddressOffset::variable(Variable(859_000 + id)),
            )
        };
        let empty = PureFactContext::new();
        let alias = StoredConditionTerm::address_offset_equal(
            &at(0).offset.clone(),
            &at(size).offset.clone(),
        );
        let earlier = empty.clone().assume_condition_field(alias.clone(), true);
        let mut resources = ResourceContext::new_with_equalities(&empty);
        for i in 0..size {
            resources = resources.unchecked_with_fact(ResourceFact::own_memory(
                crate::kernel::test_terms::int32_width_range(at(i), 0, 4, 1),
            ));
        }
        // This branch never acquired an index. Publishing into its parent
        // cannot install class IDs into the earlier branch.
        assert!(
            resources
                .concrete_read_entries(&at(size), 4, &earlier)
                .is_none()
        );
        let branch = empty.clone().assume_condition_field(alias, true);
        let sibling = empty.clone();
        let _ = crate::instrumentation::memory_index::take();
        let (((), work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                for _ in 0..4 {
                    assert!(
                        resources
                            .concrete_read_entries(&at(size), 4, &branch)
                            .is_some_and(|entries| entries.exact())
                    );
                    assert!(
                        resources
                            .concrete_write_entries(&at(size), 4, &branch)
                            .is_some_and(|entries| entries.exact())
                    );
                    // Unsupported containment stays with its existing
                    // authority checker. This measurement covers pairing and
                    // supported graph candidates, not that separate search.
                    assert!(
                        resources
                            .concrete_read_entries(&at(size), 4, &sibling)
                            .is_none()
                    );
                    assert!(
                        resources
                            .concrete_read_entries(&at(0), 4, &empty)
                            .is_some_and(|entries| entries.exact())
                    );
                }
            })
        });
        assert!(!resources.permits_memory_read(&at(size), 4, &sibling));
        assert!(
            resources
                .concrete_read_entries(&at(size), 4, &earlier)
                .is_none()
        );
        assert!(crate::instrumentation::memory_index::take().is_empty());
        samples.push((size, work, map_work));
    }
    assert!(
        samples[3].1 <= samples[0].1 * 2 + 64,
        "fork query scanned the input: {samples:?}"
    );
    assert!(
        samples[3].2 <= samples[0].2 * 4 + 512,
        "fork query rebuilt the input: {samples:?}"
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 2.0s in the parallel gate"]
fn normalization_keeps_fork_pairing_without_deferred_input_scans() {
    let mut samples = Vec::new();
    for size in [16u64, 64, 256, 1024] {
        let at = |id: u64| {
            Address::new(
                AddressBase::ExternalArgument,
                AddressOffset::variable(Variable(859_200 + id)),
            )
        };
        let parent = PureFactContext::new();
        // Removing a zero owner forces a real normalization delta.
        // The remaining entries keep their original positions.
        let mut resources =
            ResourceContext::new_with_equalities(&parent).unchecked_with_fact(ResourceFact::Own(
                Resource::Memory(crate::kernel::test_terms::int32_width_range(
                    at(size + 2),
                    0,
                    4,
                    1,
                )),
                Box::new(crate::kernel::test_terms::stored(
                    crate::kernel::test_terms::int32_literal(0),
                )),
            ));
        for i in (0..size).rev() {
            resources = resources.unchecked_with_fact(ResourceFact::own_memory(
                crate::kernel::test_terms::int32_width_range(at(i), 0, 4, 1),
            ));
        }
        let _ = crate::instrumentation::memory_index::take();
        let resources = resources.normalized(&parent);
        assert_eq!(resources.storage.facts.len(), size as usize);
        let first = parent.clone().assume_condition_field(
            StoredConditionTerm::address_offset_equal(
                &at(0).offset.clone(),
                &at(size).offset.clone(),
            ),
            true,
        );
        let sibling = parent.clone().assume_condition_field(
            StoredConditionTerm::address_offset_equal(
                &at(0).offset.clone(),
                &at(size + 1).offset.clone(),
            ),
            true,
        );
        // Publishing one child must leave the other child and parent
        // usable with their own class coordinates.
        resources.admit_memory_input(&first);
        let (((), work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                for _ in 0..4 {
                    for (facts, alias) in [
                        (&sibling, at(size + 1)),
                        (&first, at(size)),
                        (&parent, at(0)),
                    ] {
                        assert!(
                            resources
                                .concrete_read_entries(&alias, 4, facts)
                                .is_some_and(|entries| entries.exact())
                        );
                        assert!(
                            resources
                                .concrete_write_entries(&alias, 4, facts)
                                .is_some_and(|entries| entries.exact())
                        );
                        let cell = crate::kernel::test_terms::int32_width_range(alias, 0, 4, 1);
                        assert_eq!(
                            resources
                                .memory_fact_candidates(&cell, true, facts)
                                .entries
                                .len(),
                            1
                        );
                    }
                }
            })
        });
        assert!(!resources.permits_memory_read(&at(size), 4, &sibling));
        assert!(crate::instrumentation::memory_index::take().is_empty());
        samples.push((size, work, map_work));
    }
    assert!(
        samples[3].1 <= samples[0].1 * 2 + 64,
        "normalization deferred an input scan: {samples:?}"
    );
    assert!(
        samples[3].2 <= samples[0].2 * 4 + 512,
        "normalization lost registered roots: {samples:?}"
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn first_memory_occurrence_on_a_sibling_uses_closed_equality_state() {
    let mut samples = Vec::new();
    for size in [16u64, 64, 256, 1024] {
        let at = |id: u64| {
            Address::new(
                AddressBase::ExternalArgument,
                AddressOffset::variable(Variable(864_000 + id)),
            )
        };
        let initial = PureFactContext::new();
        let mut parent = initial.clone();
        let mut sibling = initial;
        for i in 0..size {
            for (context, prefix) in [(&mut parent, 865_000), (&mut sibling, 866_000)] {
                *context = context.clone().assume_condition_field(
                    crate::kernel::test_terms::root_condition::int32_equal(
                        crate::kernel::test_terms::int32_var(Variable(prefix + i)),
                        crate::kernel::test_terms::int32_var(Variable(prefix + i + 1)),
                    ),
                    true,
                );
            }
        }
        sibling = sibling.assume_condition_field(
            StoredConditionTerm::address_offset_equal(&at(0).offset.clone(), &at(1).offset.clone()),
            true,
        );
<<<<<<< HEAD
        let resources = ResourceContext::new();
        resources.admit_memory_input(&parent);
        let resources = resources.unchecked_with_fact(ResourceFact::own_memory(
            crate::kernel::test_terms::int32_width_range(at(0), 0, 4, 1),
        ));
        // The sibling registers the input itself; a lookup does not.
        resources.admit_memory_input(&sibling);
=======
        // Each branch publishes the occurrence in its own graph.
        let owner =
            ResourceFact::own_memory(crate::kernel::test_terms::int32_width_range(at(0), 0, 4, 1));
        let input = ResourceContext::new();
        let in_parent = input
            .fork_with_equalities(&parent)
            .unchecked_with_fact(owner.clone());
        let resources = input
            .fork_with_equalities(&sibling)
            .unchecked_with_fact(owner);
>>>>>>> 7813a550049655b4883b39c815432e03fa17b4ab
        let (((), work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                assert!(
                    resources
                        .concrete_read_entries(&at(1), 4, &sibling)
                        .is_some_and(|entries| entries.exact())
                );
                assert!(resources.memory_write_range(&at(1), 4, &sibling).is_some());
                assert!(resources.permits_memory_read(&at(1), 4, &sibling));
            })
        });
        assert!(!in_parent.permits_memory_read(&at(1), 4, &parent));
        samples.push((size, work, map_work));
    }
    assert!(
        samples[3].1 <= samples[0].1 * 2 + 64,
        "first occurrence scanned unrelated equality inputs: {samples:?}"
    );
    assert!(
        samples[3].2 <= samples[0].2 * 4 + 512,
        "first occurrence rebuilt equality state: {samples:?}"
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.1s in the parallel gate"]
fn whole_cell_write_merges_and_queries_do_not_scan_other_payloads() {
    for bytes in [4, C_POINTER_BYTE_WIDTH] {
        check_whole_cell_writes(bytes);
    }
}

#[cfg(not(feature = "fast-gate"))]
fn check_whole_cell_writes(bytes: u32) {
    let mut samples = Vec::new();
    for size in [16u64, 64, 256, 1024] {
        let at = |id| {
            Address::new(
                AddressBase::ExternalArgument,
                AddressOffset::variable(Variable(862_000 + id)),
            )
        };
        let owner = ResourceFact::own_memory(int32_width_range(at(0), 0, 1, bytes));
        let empty = PureFactContext::new();
        let mut resources =
            ResourceContext::new_with_equalities(&empty).unchecked_with_fact(owner.clone());
        for i in 0..size {
            // Large footprint payload at the alias, plus unrelated owners.
            resources = resources
                .unchecked_with_fact(view(&at(1), 0, 8 + i as u32 * 4))
                .unchecked_with_fact(ResourceFact::own_memory(
                    crate::kernel::test_terms::int32_literal_range(at(i + 2), 0, 1),
                ));
        }
        let ((facts, merge_work), merge_map_work) =
            crate::persistent::measure_persistent_work(|| {
                crate::instrumentation::measure_deterministic_work(|| {
                    let facts = empty.assume_condition_field(
                        StoredConditionTerm::address_offset_equal(
                            &at(0).offset.clone(),
                            &at(1).offset.clone(),
                        ),
                        true,
                    );
                    resources.admit_memory_input(&facts);
                    facts
                })
            });
        let (((), work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                let entries = resources
                    .concrete_write_entries(&at(1), bytes, &facts)
                    .unwrap();
                assert!(entries.exact());
                assert_eq!(entries.count(), 1);
                assert_eq!(
                    resources.memory_write_range(&at(1), bytes, &facts),
                    owner.memory_own_range()
                );
            })
        });
        samples.push((size, merge_work, merge_map_work, work, map_work));
    }
    assert!(
        samples[3].1 <= samples[0].1 * 2 + 32 && samples[3].3 <= samples[0].3 * 2 + 32,
        "write merge/query scanned other payloads: {samples:?}"
    );
    assert!(
        samples[3].2 <= samples[0].2 * 3 + 128 && samples[3].4 <= samples[0].4 * 3 + 128,
        "write merge/query rebuilt other payloads: {samples:?}"
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn late_offset_cell_hits_scale_with_affected_entries() {
    let mut samples = Vec::new();
    for size in [16u64, 64, 256, 1024] {
        let at = |id| {
            Address::new(
                AddressBase::ExternalArgument,
                AddressOffset::variable(Variable(853_000 + id)),
            )
        };
        let empty = PureFactContext::new();
        let mut resources = ResourceContext::new_with_equalities(&empty);
        for i in 0..size {
            resources = resources.unchecked_with_fact(view(&at(i), 0, 4));
        }
        let ((facts, update_work), update_map_work) =
            crate::persistent::measure_persistent_work(|| {
                crate::instrumentation::measure_deterministic_work(|| {
                    let facts = empty.assume_condition_field(
                        StoredConditionTerm::address_offset_equal(
                            &at(0).offset.clone(),
                            &at(size).offset.clone(),
                        ),
                        true,
                    );
                    resources.admit_memory_input(&facts);
                    facts
                })
            });
        let (((), work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                assert!(
                    resources
                        .concrete_read_entries(&at(size), 4, &facts)
                        .unwrap()
                        .exact()
                );
                assert!(resources.permits_memory_read(&at(size), 4, &facts));
            })
        });
        samples.push((size, update_work, update_map_work, work, map_work));
    }
    assert!(
        samples[3].1 <= samples[0].1 * 2 + 32,
        "merge scanned unrelated cells: {samples:?}"
    );
    assert!(
        samples[3].2 <= samples[0].2 * 3 + 128,
        "merge scanned unrelated map: {samples:?}"
    );
    assert!(
        samples[3].3 <= samples[0].3 * 2 + 32,
        "query scanned unrelated cells: {samples:?}"
    );
    assert!(
        samples[3].4 <= samples[0].4 * 3 + 128,
        "query scanned unrelated map: {samples:?}"
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 2s in the parallel gate"]
fn cell_publication_and_forks_do_not_repeat_input_registration() {
    for size in [16u64, 64, 256, 1024] {
        let at = |id| {
            Address::new(
                AddressBase::ExternalArgument,
                AddressOffset::variable(Variable(854_000 + id)),
            )
        };
        let mut facts = PureFactContext::new();
        let mut resources = ResourceContext::new_with_equalities(&facts);
        let (((), work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                for i in 0..size {
                    resources = resources.unchecked_with_fact(view(&at(i), 0, 4));
                    resources.admit_memory_input(&facts);
                    facts = facts.assume_condition_field(
                        StoredConditionTerm::address_offset_equal(
                            &at(i).offset.clone(),
                            &at(size + i).offset.clone(),
                        ),
                        true,
                    );
                    resources.admit_memory_input(&facts);
                    assert!(resources.permits_memory_read(&at(size + i), 4, &facts));
                }
                for i in 0..size {
                    let branch_resources = resources.clone();
                    let branch_facts = facts.clone().assume_condition_field(
                        StoredConditionTerm::address_offset_equal(
                            &at(0).offset.clone(),
                            &at(3 * size + i).offset.clone(),
                        ),
                        true,
                    );
                    branch_resources.admit_memory_input(&branch_facts);
                    assert!(
                        branch_resources
                            .concrete_read_entries(&at(3 * size + i), 4, &branch_facts)
                            .unwrap()
                            .exact()
                    );
                    assert!(branch_resources.permits_memory_read(
                        &at(3 * size + i),
                        4,
                        &branch_facts
                    ));
                }
            })
        });
        let logarithm = size.ilog2() as usize + 1;
        assert!(work <= 800 * size as usize, "size={size}, work={work}");
        assert!(
            map_work <= 4096 * size as usize * logarithm,
            "size={size}, map work={map_work}"
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn scratch_queries_do_not_force_input_registration_at_the_next_boundary() {
    let mut samples = Vec::new();
    for size in [16u64, 64, 256, 1024] {
        let at = |id| {
            Address::new(
                AddressBase::ExternalArgument,
                AddressOffset::variable(Variable(856_000 + id)),
            )
        };
        let facts = PureFactContext::new();
        let mut resources = ResourceContext::new_with_equalities(&facts);
        for i in 0..size {
            resources = resources.unchecked_with_fact(view(&at(i), 0, 4));
        }
        let scratch = facts.clone();
        assert!(
            resources
                .concrete_read_entries(&at(size), 4, &scratch)
                .is_none()
        );
        let (((), work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                resources.admit_memory_input(&facts)
            })
        });
        samples.push((size, work, map_work));
    }
    assert!(
        samples[3].1 <= samples[0].1 * 2 + 32,
        "scratch query discarded the input checkpoint: {samples:?}"
    );
    assert!(
        samples[3].2 <= samples[0].2 * 3 + 128,
        "scratch query reattached unrelated input: {samples:?}"
    );
}

#[test]
fn cell_footprint_merges_and_queries_do_not_scan_other_sizes() {
    let mut samples = Vec::new();
    for size in [8u32, 32, 128, 512] {
        let at = |id: u64| {
            Address::new(
                AddressBase::ExternalArgument,
                AddressOffset::variable(Variable(859_000 + id)),
            )
        };
        let (owner, alias) = (at(0), at(1));
        let empty = PureFactContext::new();
        let mut resources =
            ResourceContext::new_with_equalities(&empty).unchecked_with_fact(view(&owner, 0, 4));
        for i in 0..size {
            resources = resources.unchecked_with_fact(view(&alias, 0, 8 + i * 4));
        }
        let (((), work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                let facts = empty.assume_condition_field(
                    StoredConditionTerm::address_offset_equal(
                        &owner.offset.clone(),
                        &alias.offset.clone(),
                    ),
                    true,
                );
                resources.admit_memory_input(&facts);
                let candidates = resources.concrete_read_entries(&alias, 4, &facts).unwrap();
                assert!(candidates.exact());
                assert_eq!(candidates.count(), 1);
                assert!(resources.permits_memory_read(&alias, 4, &facts));
            })
        });
        samples.push((size, work, map_work));
    }
    eprintln!("selected footprint work: {samples:?}");
    assert!(
        samples[3].1 <= samples[0].1 * 2 + 32,
        "merge/query scanned other footprints: {samples:?}"
    );
    assert!(
        samples.windows(2).all(|pair| pair[1].2 <= pair[0].2 + 64),
        "merge/query rebuilt the larger footprint payload: {samples:?}"
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.7s in the parallel gate"]
fn interval_selection_is_indexed_beside_same_class_non_suppliers() {
    let base = Address::symbolic(Variable(895_030));
    let alias = Address::symbolic(Variable(895_031));
    let facts = PureFactContext::new()
        .assume_condition_field(
            crate::kernel::test_terms::root_condition::int32_equal(
                crate::kernel::test_terms::int32_var(Variable(895_032)),
                crate::kernel::test_terms::int32_var(Variable(895_033)),
            ),
            true,
        )
        .assume_condition_field(
            StoredConditionTerm::address_equal(&base.clone(), &alias.clone()),
            true,
        );
    let mut samples = Vec::new();
    for size in [16u32, 64, 256, 1024] {
        let mut resources =
            ResourceContext::new_with_equalities(&facts).unchecked_with_fact(view(&base, 0, 32));
        for i in 0..size {
            resources = resources.unchecked_with_fact(view(&base, 1024 + i * 32, 1040 + i * 32));
        }
        let query = alias.offset_by_bytes(8);
        let (((), work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                let mut entries = resources.concrete_read_entries(&query, 4, &facts).unwrap();
                let entry = entries.next().expect("one supplier");
                assert_eq!(entries.address(entry), Some(base.offset_by_bytes(8)));
                assert!(entries.next().is_none());
                assert!(resources.permits_memory_read(&query, 4, &facts));
                assert!(!resources.permits_memory_read(&alias.offset_by_bytes(64), 4, &facts));
            })
        });
        samples.push((work, map_work));
    }
    assert!(
        samples[3].0 <= samples[0].0 * 2 + 64,
        "same-class supplier scan: {samples:?}"
    );
    assert!(
        samples[3].1 <= samples[0].1 * 4 + 512,
        "same-class payload scan: {samples:?}"
    );
}

#[test]
fn write_permission_does_not_enumerate_covering_views() {
    let base = Address::symbolic(Variable(960_200));
    let facts = PureFactContext::new();
    let mut samples = Vec::new();
    for size in [4u32, 16, 64, 256] {
        let mut resources = ResourceContext::new_with_equalities(&facts);
        for i in 0..size {
            resources = resources.unchecked_with_fact(view(&base, 0, 8 + i));
        }
        resources = resources.unchecked_with_fact(ResourceFact::own_memory(
            crate::kernel::test_terms::int32_width_range(base.clone(), 0, 4, 1),
        ));
        resources.admit_memory_input(&facts);
        let (((), work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                assert!(
                    resources
                        .memory_write_range(&base.offset_by_bytes(1), 1, &facts)
                        .is_some()
                );
            })
        });
        samples.push((size, work, map_work));
    }
    assert!(
        samples
            .iter()
            .all(|(_, work, _)| *work <= samples[0].1 * 2 + 32),
        "write candidate selection enumerated read authority: {samples:?}"
    );
    assert!(
        samples
            .iter()
            .all(|(_, _, work)| *work <= samples[0].2 * 3 + 128),
        "write candidate selection visited covering views: {samples:?}"
    );
    {
        let costs = samples.iter().map(|x| x.1).collect::<Vec<_>>();
        let indexed = |costs: &[usize]| costs.iter().all(|work| *work <= costs[0] + 64);
        assert!(indexed(&costs), "indexed work: {costs:?}");
        let scanned = costs
            .iter()
            .zip([4u32, 16, 64, 256])
            .map(|(work, size)| work + usize::try_from(size).unwrap())
            .collect::<Vec<_>>();
        assert!(
            !indexed(&scanned),
            "the smaller fixture must detect a visit per unrelated item: {costs:?}"
        );
    }
    {
        // The first query also registers the selected pointer. Keep its
        // original bound, and calibrate indexed lookup on the three warm sizes.
        let costs = samples[1..].iter().map(|x| x.2).collect::<Vec<_>>();
        let indexed = |costs: &[usize]| costs.iter().all(|work| *work <= costs[0] + 128);
        assert!(indexed(&costs), "indexed work: {costs:?}");
        let scanned = costs
            .iter()
            .zip([16u32, 64, 256])
            .map(|(work, size)| work + usize::try_from(size).unwrap())
            .collect::<Vec<_>>();
        assert!(
            !indexed(&scanned),
            "the smaller fixture must detect a visit per unrelated item: {costs:?}"
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 2.0s in the parallel gate"]
fn symbolic_write_permission_does_not_search_views() {
    use crate::kernel::test_terms as t;
    let base = Address::symbolic(Variable(961_000));
    let alias = Address::symbolic(Variable(961_001));
    let i = t::int32_variable(961_002);
    let n = t::int32_variable(961_003);
    let facts = PureFactContext::new()
        .assume_condition_field(
            StoredConditionTerm::address_equal(&base.clone(), &alias.clone()),
            true,
        )
        .assume_condition_field(
            t::root_condition::signed_less_equal(t::int32_literal(1), i.clone()),
            true,
        )
        .assume_condition_field(
            t::root_condition::signed_less_than(i.clone(), n.clone()),
            true,
        );
    let query = base.offset_by_elements(t::view(&i), 1);
    let owned = t::int32_width_range(base.clone(), 1, &n, 1);
    let mut samples = Vec::new();
    for size in [16u32, 64, 256, 1024] {
        let mut resources = ResourceContext::new_with_equalities(&facts);
        for k in 0..size {
            resources = resources.unchecked_with_fact(ResourceFact::view_memory(
                t::int32_width_range(base.clone(), k, &n, 1),
            ));
        }
        resources = resources.unchecked_with_fact(ResourceFact::own_memory(owned.clone()));
        resources.admit_memory_input(&facts);
        let (((), work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                assert_eq!(
                    resources.memory_write_range(&query, 1, &facts),
                    Some(&owned)
                );
            })
        });
        samples.push((size, work, map_work));
    }
    assert!(
        samples
            .iter()
            .all(|(_, work, _)| *work <= samples[0].1 * 2 + 64),
        "symbolic write searched view suppliers: {samples:?}"
    );
    assert!(
        samples
            .iter()
            .all(|(_, _, work)| *work <= samples[0].2 * 4 + 512),
        "symbolic write visited an ambient index: {samples:?}"
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.8s in the parallel gate"]
fn symbolic_partition_read_start_is_indexed_without_searching_other_ranges() {
    use crate::kernel::test_terms as t;
    let base = Address::symbolic(Variable(899_000));
    let i = t::int32_variable(899_001);
    let split = t::int32_variable(899_002);
    let end = t::int32_variable(899_003);
    let query = base.offset_by_elements(t::view(&i), 1);
    let mut samples = Vec::new();
    for size in [16u32, 64, 256, 1024] {
        let empty = PureFactContext::new();
        let mut resources = ResourceContext::new_with_equalities(&empty)
            .unchecked_with_fact(ResourceFact::view_memory(t::int32_width_range(
                base.clone(),
                0,
                &split,
                1,
            )))
            .unchecked_with_fact(ResourceFact::view_memory(t::int32_width_range(
                base.clone(),
                &split,
                &end,
                1,
            )));
        for k in 1..=size {
            resources = resources.unchecked_with_fact(ResourceFact::view_memory(
                t::int32_width_range(base.clone(), k, &end, 1),
            ));
        }
        let facts = empty
            .clone()
            .assume_condition_field(
                t::root_condition::signed_less_equal(t::int32_literal(0), i.clone()),
                true,
            )
            .assume_condition_field(
                t::root_condition::signed_less_than(i.clone(), split.clone()),
                true,
            );
        let (((), work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                assert!(resources.permits_memory_read(&query, 1, &facts));
            })
        });
        assert!(!resources.permits_memory_read(&query, 1, &empty));
        assert!(resources.memory_write_range(&query, 1, &facts).is_none());
        samples.push((size, work, map_work));
    }
    assert!(
        samples[3].1 <= samples[0].1 * 2 + 64,
        "read searched partitions: {samples:?}"
    );
    assert!(
        samples[3].2 <= samples[0].2 * 4 + 512,
        "read traversed unrelated payloads: {samples:?}"
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.8s in the parallel gate"]
fn indexed_memory_support_and_fragment_consumption_ignore_unrelated_spans() {
    let p = Address::symbolic(Variable(975_000));
    let q = Address::symbolic(Variable(975_001));
    let empty = PureFactContext::new();
    let facts = empty.clone().assume_condition_field(
        StoredConditionTerm::address_equal(&p.clone(), &q.clone()),
        true,
    );
    let own = |base: &Address, start: u32, end: u32| {
        ResourceFact::own_memory(crate::kernel::test_terms::int32_width_range(
            base.clone(),
            start,
            end,
            1,
        ))
    };
    let mut samples = Vec::new();
    for size in [16u32, 64, 256, 1024] {
        let left = own(&p, 4u32, 10u32);
        let right = own(&p, 10u32, 16u32);
        let mut resources = ResourceContext::new_with_equalities(&facts)
            .unchecked_with_fact(left.clone())
            .unchecked_with_fact(right);
        for i in 0..size {
            resources = resources.unchecked_with_fact(own(&p, 32 + i * 4, 34 + i * 4));
        }
        let whole = own(&q, 6u32, 14u32);
        let piece = view(&q, 6, 8);
        let occurrence = resources.occurrences_for_fact(&left)[0];
        let (((), work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                assert_eq!(
                    resources.directly_supporting_fact(&piece, &facts),
                    Some(&left)
                );
                assert_eq!(
                    resources.directly_supporting_owned_entry(&piece, &facts),
                    Some((occurrence, &left))
                );
                assert!(resources.satisfies_fact(&whole, &facts));
                assert!(
                    resources
                        .directly_supporting_owned_entry(&whole, &facts)
                        .is_none()
                );
                let consumed = resources
                    .clone()
                    .without_fact_incrementally(&whole, &facts)
                    .unwrap();
                assert!(consumed.satisfies_fact(&own(&q, 4u32, 6u32), &facts));
                assert!(consumed.satisfies_fact(&own(&q, 14u32, 16u32), &facts));
                assert!(!consumed.satisfies_fact(&whole, &facts));
                assert!(resources.satisfies_fact(&whole, &facts));
                assert!(!resources.satisfies_fact(&own(&q, 16u32, 20u32), &facts));
            })
        });
        samples.push((size, work, map_work));
        assert!(!resources.satisfies_fact(&whole, &empty));
        let gapped = resources
            .clone()
            .without_exact_representation(&left)
            .unwrap()
            .unchecked_with_fact(own(&p, 4u32, 7u32));
        assert!(!gapped.satisfies_fact(&whole, &facts));
        assert!(gapped.without_fact_incrementally(&whole, &facts).is_none());
        let views =
            ResourceContext::new_with_equalities(&facts).unchecked_with_fact(view(&p, 4, 16));
        assert!(!views.satisfies_fact(&whole, &facts));
        assert!(views.without_fact_incrementally(&whole, &facts).is_none());
    }
    assert!(
        samples[3].1 <= samples[0].1 * 2 + 128,
        "memory support searched unrelated spans: {samples:?}"
    );
    assert!(
        samples[3].2 <= samples[0].2 * 4 + 512,
        "memory support rebuilt unrelated input: {samples:?}"
    );
}

#[test]
fn explicit_memory_fragment_composition_scales_with_selected_input() {
    let base = Address::symbolic(Variable(977_000));
    let facts = PureFactContext::new();
    let mut samples = Vec::new();
    for size in [4u32, 16, 64, 256] {
        let mut resources = ResourceContext::new_with_equalities(&facts);
        for i in 0..size {
            resources = resources.unchecked_with_fact(ResourceFact::own_memory(
                crate::kernel::test_terms::int32_width_range(base.clone(), i, i + 1, 1),
            ));
        }
        let required = ResourceFact::own_memory(crate::kernel::test_terms::int32_width_range(
            base.clone(),
            0,
            size,
            1,
        ));
        let ((consumed, work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                resources
                    .without_fact_incrementally(&required, &facts)
                    .unwrap()
            })
        });
        assert!(consumed.is_empty());
        samples.push((size as usize, work, map_work));
    }
    let (base_size, base_work, base_map) = samples[0];
    for (size, work, map_work) in &samples {
        let scale = (size * (size.ilog2() as usize + 1))
            .div_ceil(base_size * (base_size.ilog2() as usize + 1));
        assert!(
            *work <= base_work * scale * 2 + 128,
            "fragment composition exceeded selected input: {samples:?}"
        );
        assert!(
            *map_work <= base_map * scale * 2 + 512,
            "fragment composition rebuilt ambient input: {samples:?}"
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 2.1s in the parallel gate"]
fn direct_memory_support_does_not_enumerate_overlapping_views() {
    let p = Address::symbolic(Variable(976_000));
    let q = Address::symbolic(Variable(976_001));
    let facts = PureFactContext::new().assume_condition_field(
        StoredConditionTerm::address_equal(&p.clone(), &q.clone()),
        true,
    );
    for late_owner in [false, true] {
        for bytes in [4u32, 4096] {
            let owner = ResourceFact::own_memory(crate::kernel::test_terms::int32_width_range(
                p.clone(),
                0,
                bytes,
                1,
            ));
            let mut samples = Vec::new();
            for size in [16u32, 64, 256, 1024] {
                let mut resources = ResourceContext::new_with_equalities(&facts);
                if !late_owner {
                    resources = resources.unchecked_with_fact(owner.clone());
                }
                for i in 0..size {
                    resources = resources.unchecked_with_fact(view(&p, 0, 8 + i));
                }
                if late_owner {
                    resources = resources.unchecked_with_fact(owner.clone());
                }
                let required = view(&q, 0, bytes);
                let ((), work) = crate::persistent::measure_persistent_work(|| {
                    let support = resources
                        .directly_supporting_fact(&required, &facts)
                        .unwrap();
                    assert!(!resources.occurrences_for_fact(support).is_empty());
                    assert!(resources.satisfies_fact(&required, &facts));
                });
                samples.push(work);
            }
            assert!(
                samples.iter().all(|work| *work <= samples[0] * 3 + 128),
                "direct {bytes}-byte support (late owner: {late_owner}) enumerated overlapping views: {samples:?}"
            );
        }
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.5s in the parallel gate"]
fn symbolic_fragment_support_follows_indexed_endpoint_successors() {
    use crate::kernel::test_terms as t;
    let p = Address::symbolic(Variable(977_000));
    let i = t::int32_variable(977_001);
    let n = t::int32_variable(977_002);
    let middle = t::int32_variable(977_003);
    let next = t::int32_sum(i.clone(), t::int32_literal(1));
    let facts = PureFactContext::new()
        .assume_condition_field(
            t::root_condition::written_comparison(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                [&n, &t::int32_literal(4)],
            ),
            true,
        )
        .assume_condition_field(
            t::root_condition::written_comparison(
                MachineIntegerType::Int32,
                CompareRelation::Equal,
                [&i, &middle],
            ),
            true,
        )
        .assume_condition_field(
            t::root_condition::signed_greater_equal(i.clone(), t::int32_literal(0)),
            true,
        )
        .assume_condition_field(
            t::root_condition::signed_less_than(i.clone(), n.clone()),
            true,
        );
    let own = |start, end| ResourceFact::own_memory(t::int32_width_range(p.clone(), start, end, 4));
    let required = own(t::int32_literal(0), n.clone());
    let mut samples = Vec::new();
    for size in [16u32, 64, 256, 1024] {
        let mut resources = ResourceContext::new_with_equalities(&facts)
            .unchecked_with_fact(own(t::int32_literal(0), i.clone()))
            .unchecked_with_fact(own(next.clone(), n.clone()))
            .unchecked_with_fact(own(middle.clone(), next.clone()))
            .unchecked_with_fact(ResourceFact::view_memory(t::int32_width_range(
                p.clone(),
                &middle,
                &next,
                4,
            )));
        for k in 0..size {
            resources = resources.unchecked_with_fact(own(
                t::int32_literal(100 + 4 * k),
                t::int32_literal(102 + 4 * k),
            ));
        }
        let (((), work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                assert!(resources.satisfies_fact(&required, &facts));
                assert!(
                    resources
                        .satisfies_fact(&own(t::int32_literal(0), t::int32_literal(4)), &facts)
                );
                assert!(
                    resources
                        .clone()
                        .without_fact_incrementally(&required, &facts)
                        .is_some()
                );
            })
        });
        samples.push((work, map_work));
        // A missing middle fragment cannot be bridged by unrelated same-base holdings.
        let gap = resources
            .clone()
            .without_fact_incrementally(&own(i.clone(), next.clone()), &facts)
            .unwrap();
        assert!(!gap.satisfies_fact(&required, &facts));
    }
    for (work, map_work) in &samples {
        assert!(
            *work <= samples[0].0 * 2 + 128,
            "symbolic fragment checker scanned ambient spans: {samples:?}"
        );
        assert!(
            *map_work <= samples[0].1 * 4 + 512,
            "symbolic endpoint traversal scanned ambient spans: {samples:?}"
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.9s in the parallel gate"]
fn ordered_symbolic_subrange_selects_its_retained_residual_without_scanning() {
    use crate::kernel::test_terms as t;
    let p = Address::symbolic(Variable(978_000));
    let i = t::int32_variable(978_001);
    let j = t::int32_variable(978_002);
    let n = t::int32_variable(978_003);
    let next_i = t::int32_sum(i.clone(), t::int32_literal(1));
    let next_j = t::int32_sum(j.clone(), t::int32_literal(1));
    let facts = PureFactContext::new()
        .assume_condition_field(
            t::root_condition::signed_greater_equal(i.clone(), t::int32_literal(0)),
            true,
        )
        .assume_condition_field(
            t::root_condition::signed_greater_equal(j.clone(), t::int32_literal(0)),
            true,
        )
        .assume_condition_field(
            t::root_condition::signed_less_than(i.clone(), j.clone()),
            true,
        )
        .assume_condition_field(
            t::root_condition::signed_less_than(j.clone(), n.clone()),
            true,
        );
    let own = |start, end| ResourceFact::own_memory(t::int32_width_range(p.clone(), start, end, 4));
    let tail = own(next_i, n);
    let required = own(j.clone(), next_j);
    let shifted = ResourceFact::own_memory(t::int32_literal_range(
        p.offset_by_int32_elements(t::view(&j)),
        0,
        1,
    ));
    let mut samples = Vec::new();
    for size in [16u32, 64, 256, 1024] {
        let mut resources = ResourceContext::new_with_equalities(&facts)
            .unchecked_with_fact(own(t::int32_literal(0), i.clone()))
            .unchecked_with_fact(tail.clone());
        for k in 0..size {
            resources = resources.unchecked_with_fact(own(
                t::int32_literal(100 + 4 * k),
                t::int32_literal(102 + 4 * k),
            ));
        }
        let (((), work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                for required in [&required, &shifted] {
                    assert_eq!(
                        resources.directly_supporting_fact(required, &facts),
                        Some(&tail)
                    );
                    assert_eq!(
                        resources
                            .directly_supporting_owned_entry(required, &facts)
                            .unwrap()
                            .1,
                        &tail
                    );
                    assert!(resources.satisfies_fact(required, &facts));
                    assert!(
                        resources
                            .clone()
                            .without_fact_incrementally(required, &facts)
                            .is_some()
                    );
                }
            })
        });
        samples.push((work, map_work));
    }
    for (work, map_work) in &samples {
        assert!(
            *work <= samples[0].0 * 2 + 128,
            "ordered residual selection scanned ambient spans: {samples:?}"
        );
        assert!(
            *map_work <= samples[0].1 * 4 + 512,
            "ordered residual index scanned ambient spans: {samples:?}"
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.1s in the parallel gate"]
fn constant_memory_miss_ignores_unrelated_zero_bound_neighbors() {
    let p = Address::symbolic(Variable(980_000));
    let required = view(&p, 0, 1);
    let mut samples = Vec::new();
    for size in [16u32, 64, 256, 1024] {
        let mut facts = PureFactContext::new();
        for k in 0..size {
            facts = facts.assume_condition_field(
                crate::kernel::test_terms::root_condition::signed_greater_equal(
                    crate::kernel::test_terms::int32_var(Variable(980_001 + u64::from(k))),
                    crate::kernel::test_terms::int32_literal(0),
                ),
                true,
            );
        }
        let resources =
            ResourceContext::new_with_equalities(&facts).unchecked_with_fact(view(&p, 10, 20));
        let (((), work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                assert!(
                    resources
                        .directly_supporting_fact(&required, &facts)
                        .is_none()
                );
                assert!(!resources.satisfies_fact(&required, &facts));
            })
        });
        samples.push((work, map_work));
    }
    for (work, map_work) in &samples {
        assert!(
            *work <= samples[0].0 * 2 + 128,
            "constant miss searched unrelated bounds: {samples:?}"
        );
        assert!(
            *map_work <= samples[0].1 * 3 + 128,
            "constant miss visited unrelated bounds: {samples:?}"
        );
    }
}

#[test]
fn composition_object_evidence_ignores_unrelated_admitted_sources() {
    let external = |id: u64| {
        Address::new(
            AddressBase::ExternalArgument,
            AddressOffset::variable(Variable(899_000 + id)),
        )
    };
    let target = external(0);
    let target_fact = view(&target, 0, 4);
    let mut samples = Vec::new();
    for size in [16u64, 64, 256, 1024] {
        let mut facts = PureFactContext::new();
        for id in 1..=size {
            facts = facts.assume_proposition(Proposition::ResourceComposition(
                ResourceContext::new().unchecked_with_fact(view(&external(id), 0, 4)),
            ));
        }
        let sibling = facts.clone();
        facts = facts.assume_proposition(Proposition::ResourceComposition(
            ResourceContext::new().unchecked_with_fact(target_fact.clone()),
        ));
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            assert_eq!(
                facts
                    .composition_object_resources
                    .memory_object_evidence(&target, &facts),
                Some(&target_fact)
            );
            assert!(
                sibling
                    .composition_object_resources
                    .memory_object_evidence(&target, &sibling)
                    .is_none()
            );
        });
        samples.push(work);
    }
    assert!(
        samples[3] <= samples[0] + 40,
        "composition lookup searched unrelated sources: {samples:?}"
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.5s in the parallel gate"]
fn composition_provenance_admission_follows_sibling_deltas_not_the_shared_frame() {
    let pointer = |id: u64| Address::symbolic(Variable(901_000 + id));
    let dormant = ResourceFact::own_memory(crate::kernel::test_terms::int32_width_range(
        pointer(0),
        0,
        4,
        1,
    ));
    let left_fact = view(&pointer(1), 0, 4);
    let right_fact = view(&pointer(2), 0, 4);
    let mut samples = Vec::new();
    for size in [16u64, 64, 256, 1024] {
        let empty = PureFactContext::new();
        let mut common =
            ResourceContext::new_with_equalities(&empty).unchecked_with_fact(dormant.clone());
        for id in 3..size + 3 {
            common = common.unchecked_with_fact(view(&pointer(id), 0, 4));
        }
        // Independently consumed histories have a common prefix that still
        // contains dormant. Neither admitted source actually contains it.
        let left = common
            .clone()
            .without_fact_incrementally(&dormant, &empty)
            .unwrap()
            .unchecked_with_fact(left_fact.clone());
        let right = common
            .clone()
            .without_fact_incrementally(&dormant, &empty)
            .unwrap()
            .unchecked_with_fact(right_fact.clone());
        let parent = empty
            .clone()
            .assume_proposition(Proposition::ResourceComposition(left));
        let (facts, work) = crate::instrumentation::measure_deterministic_work(|| {
            parent
                .clone()
                .assume_proposition(Proposition::ResourceComposition(right))
        });
        assert_eq!(
            facts
                .composition_object_resources
                .memory_object_evidence(&pointer(2), &facts),
            Some(&right_fact)
        );
        assert!(
            facts
                .composition_object_resources
                .memory_object_evidence(&pointer(0), &facts)
                .is_none()
        );
        assert!(
            parent
                .composition_object_resources
                .memory_object_evidence(&pointer(2), &parent)
                .is_none()
        );
        let (returned, returning_work) = crate::instrumentation::measure_deterministic_work(|| {
            facts.assume_proposition(Proposition::ResourceComposition(common))
        });
        assert_eq!(
            returned
                .composition_object_resources
                .memory_object_evidence(&pointer(0), &returned),
            Some(&dormant)
        );
        samples.push(work + returning_work);
    }
    assert!(
        samples[3] <= samples[0] + 40,
        "source admission visited the shared frame: {samples:?}"
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.8s in the parallel gate"]
fn captured_interior_pointer_reads_keep_owned_bounds_and_opaque_base_identity() {
    use crate::kernel::test_terms as t;
    let _session = crate::kernel::VerificationSession::enter();
    let memory = SymbolicMemory::new();
    let empty = PureFactContext::new();
    let read = |id| {
        let paths = crate::kernel::eval::evaluate_logical_memory_load_paths(
            &memory,
            Address::symbolic(Variable(id)),
            ProgramType::Int32.ptr(),
            Vec::new().into(),
            Vec::new(),
            &empty,
        );
        let ExpressionOutcome::Value(ProgramValue::Pointer(value)) = &paths[0].outcome else {
            panic!("pointer read")
        };
        value.address().clone()
    };
    let base = read(972_100);
    let unrelated = read(972_101);
    let captured = Address::symbolic(Variable(972_102));
    let i = t::int32_variable(972_103);
    let n = t::int32_variable(972_104);
    // The owner is admitted before the facts fork, so every fork holds it.
    let range = t::int32_width_range(base.clone(), 0, &n, 4);
    let owner = ResourceFact::own_memory(range.clone());
    let resources = ResourceContext::new_with_equalities(&empty).unchecked_with_fact(owner.clone());
    resources.admit_memory_input(&empty);
    let bounds = empty
        .clone()
        .assume_condition_field(
            t::root_condition::signed_less_equal(t::int32_literal(0), i.clone()),
            true,
        )
        .assume_condition_field(
            t::root_condition::signed_less_than(i.clone(), n.clone()),
            true,
        );
    let relation = StoredConditionTerm::address_equal(
        &captured.clone(),
        &base.offset_by_elements(t::view(&i), 4),
    );
    let facts = bounds
        .clone()
        .assume_condition_field(relation.clone(), true);
<<<<<<< HEAD
    let range = t::int32_width_range(base.clone(), 0, &n, 4);
    let owner = ResourceFact::own_memory(range.clone());
    let resources = ResourceContext::new_with_equalities(&empty).unchecked_with_fact(owner.clone());
    for context in [&empty, &bounds, &facts] {
        resources.admit_memory_input(context);
    }
=======
>>>>>>> 7813a550049655b4883b39c815432e03fa17b4ab
    assert_eq!(
        resources.memory_write_range(&captured, 4, &facts),
        Some(&range)
    );
    assert!(
        resources
            .memory_write_range(&captured, 4, &bounds)
            .is_none()
    );
    assert!(
        resources
            .memory_write_range(
                &captured,
                4,
                &empty.clone().assume_condition_field(relation.clone(), true)
            )
            .is_none()
    );
    assert!(
        resources
            .memory_write_range(&unrelated, 4, &facts)
            .is_none()
    );
    // A separate, noncontradictory context says only that the capture is at n.
    let end_only = bounds.clone().assume_condition_field(
        StoredConditionTerm::address_equal(
            &captured.clone(),
            &base.offset_by_elements(t::view(&n), 4),
        ),
        true,
    );
    assert!(
        resources
            .memory_write_range(&captured, 4, &end_only)
            .is_none()
    );
    let views = ResourceContext::new_with_equalities(&facts)
        .unchecked_with_fact(ResourceFact::view_memory(range));
    views.admit_memory_input(&facts);
    assert!(views.memory_write_range(&captured, 4, &facts).is_none());
    let mut samples = Vec::new();
    for size in [0u64, 32, 128, 512] {
        let mut context = facts.clone();
        let named = |k: u64| Address::symbolic(Variable(980_000 + k));
        for k in 0..size {
            let (p, q) = (named(k * 2), named(k * 2 + 1));
            context =
                context.assume_condition_field(StoredConditionTerm::address_equal(&p, &q), true);
        }
        let mut frame = resources.fork_with_equalities(&context);
        for k in 0..size {
            frame = frame.unchecked_with_fact(ResourceFact::own_memory(t::int32_literal_range(
                named(k * 2),
                0,
                1,
            )));
        }
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..16 {
                assert!(frame.memory_write_range(&captured, 4, &context).is_some());
            }
        });
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] * 4 + 512),
        "captured address queried unrelated state: {samples:?}"
    );
}

// A modular reference result must retain its checked base even beside other
// owners in the same external address space. Equality selects that occurrence;
// the existing owner, width and signed bounds still authorize the access.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.9s in the parallel gate"]
fn captured_interior_address_selects_its_base_beside_same_block_owners() {
    use crate::kernel::test_terms as t;
    let _session = crate::kernel::VerificationSession::enter();
    let base = Address::new(
        AddressBase::ExternalArgument,
        AddressOffset::variable(Variable(973_100)),
    );
    let captured = Address::symbolic(Variable(973_101));
    let i = t::int32_variable(973_102);
    let n = t::int32_variable(973_103);
    let empty = PureFactContext::new();
    let facts = empty
        .clone()
        .assume_condition_field(
            StoredConditionTerm::address_equal(
                &captured.clone(),
                &base.offset_by_elements(t::view(&i), 4),
            ),
            true,
        )
        .assume_condition_field(
            t::root_condition::signed_less_equal(t::int32_literal(0), i.clone()),
            true,
        )
        .assume_condition_field(t::root_condition::signed_less_than(i, n.clone()), true);
    let range = t::int32_width_range(base, 0, &n, 4);
    let mut samples = Vec::new();
    for size in [16u64, 64, 256, 1024] {
        let mut frame = ResourceContext::new_with_equalities(&facts)
            .unchecked_with_fact(ResourceFact::own_memory(range.clone()));
        for k in 0..size {
            let field = Address::new(
                AddressBase::ExternalArgument,
                AddressOffset::variable(Variable(974_000 + k)),
            );
            frame = frame.unchecked_with_fact(ResourceFact::own_memory(t::int32_width_range(
                field, 0, 1, 8,
            )));
        }
        let sibling = frame.clone();
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..16 {
                assert_eq!(frame.memory_write_range(&captured, 4, &facts), Some(&range));
                assert!(frame.permits_memory_read(&captured, 4, &facts));
            }
        });
        assert!(sibling.memory_write_range(&captured, 4, &empty).is_none());
        samples.push(work);
    }
    assert!(
        samples[3] <= samples[0] * 4 + 512,
        "captured base lookup scanned unrelated owners: {samples:?}"
    );
}

#[test]
fn a_cold_small_memory_index_skips_unrelated_pointer_merge_history() {
    let mut samples = Vec::new();
    for size in [4u64, 32, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut graph = EqualityGraph::default();
        let unrelated = Address::symbolic(Variable(870_000));
        for id in 1..=size {
            graph.add_equality(&unrelated, &Address::symbolic(Variable(870_000 + id)));
        }
        let kept = Address::new("local:cold-contract".into(), AddressOffset::constant(0));
        let resources = ResourceContext::new().unchecked_with_fact(view(&kept, 0, 4));
        let (index, work) = crate::instrumentation::measure_deterministic_work(|| {
            resources.memory_query_in_graph(&graph, MemoryQuery::Address(&kept))
        });
        assert!(
            !index.points_initialized,
            "a raw lookup must not publish read authority"
        );
        assert!(index.addresses.classes.contains_key(&kept.base));
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 16),
        "{samples:?}"
    );
}

#[test]
fn unregistered_interval_lookup_checks_one_supplier_in_a_growing_alias_class() {
    let mut samples = Vec::new();
    for size in [4u64, 32, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let at = |i: u64| Address::symbolic(Variable(871_000 + i));
        let mut graph = EqualityGraph::default();
        graph.add_equality(&at(0).offset_by_bytes(4), &at(1));
        for id in 2..=size {
            graph.add_equality(&at(0), &at(id));
        }
        let raw = ResourceContext::new().unchecked_with_fact(view(&at(1), 0, 4));
        let lookup = |pointer: Address, owned| {
            let index = raw.memory_query_in_graph(&graph, MemoryQuery::Address(&pointer));
            assert!(!index.points_initialized);
            ResourceContext::indexed_access_entries(&index, &pointer, 4, owned)
        };
        let _ = crate::instrumentation::memory_index::take();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            let hit = at(size).offset_by_bytes(4);
            let mut candidates = lookup(hit.clone(), false).expect("translated interval");
            assert!(candidates.next().is_some());
            assert!(candidates.next().is_none());
            // The raw bucket supplies a positive witness only. A view cannot
            // supply a write or prove the absence of another interval.
            assert!(lookup(hit, true).is_none());
            assert!(lookup(at(size).offset_by_bytes(8), false).is_none());
        });
        assert!(MemoryFrames::get(&graph, &raw.storage).is_none());
        assert!(crate::instrumentation::memory_index::take().is_empty());
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 32),
        "{samples:?}"
    );
}

#[test]
fn cold_read_queries_ignore_unrelated_classes_and_resource_ranges() {
    let pointer = |id| Address::symbolic(Variable(id));
    let mut samples = Vec::new();
    for size in [4u64, 16, 64, 256] {
        let mut context = PureFactContext::new();
        let mut resources = ResourceContext::new();
        for index in 0..size {
            let a = pointer(990_000 + index * 2);
            let b = pointer(990_001 + index * 2);
            context = context
                .assume_condition_field(StoredConditionTerm::address_equal(&a, &b.clone()), true);
            resources = resources.unchecked_with_fact(ResourceFact::view_memory(
                crate::kernel::test_terms::int32_literal_range(b, 0, 1),
            ));
        }
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            assert!(resources.permits_memory_read(&pointer(990_000), 4, &context));
            // A raw lookup does not publish a partial frame that could hide
            // an alias in a different class on the next query.
            assert!(resources.permits_memory_read(&pointer(990_002), 4, &context));
        });
        samples.push(work);
    }
    assert!(
        samples.iter().max().unwrap() - samples.iter().min().unwrap() < 64,
        "{samples:?}"
    );
}

#[test]
fn an_indexed_read_supplier_does_not_resolve_its_pointer_history() {
    let mut samples = Vec::new();
    for size in [4u64, 8, 16, 32] {
        let _session = crate::kernel::VerificationSession::enter();
        let field = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0));
        let stored = Address::symbolic(Variable(9_930_000));
        let mut memory = SymbolicMemory::new().store(
            field.clone(),
            ProgramValue::typed_pointer(stored, ProgramType::Int32.ptr()),
        );
        for i in 0..size {
            memory = memory.store(
                Address::new(AddressBase::Heap(i), AddressOffset::constant(0)),
                crate::kernel::test_terms::int32_literal_value(1),
            );
        }
        let retained_state = crate::kernel::intern_memory_ref(&memory);
        let variable = crate::kernel::load_variable_for_cell_with_origin(
            &crate::kernel::ProgramPoint::starting_at(retained_state.memory()),
            &field,
            LoadKind::of_type(ProgramType::Int32.ptr()).unwrap(),
            C_POINTER_BYTE_WIDTH,
            &crate::kernel::ProgramPoint::starting_at(retained_state.memory()),
        );
        let pointer =
            Address::loaded_from_operand((&crate::kernel::test_terms::uint64_var(variable)).into())
                .unwrap();
        let context = PureFactContext::new();
        context.register_pointer_read(&pointer, &retained_state, &field);
        let resources = ResourceContext::new_with_equalities(&context).unchecked_with_fact(
            ResourceFact::own_memory(crate::kernel::test_terms::int32_width_range(
                pointer.clone(),
                0,
                8,
                1,
            )),
        );
        let (found, work) = crate::instrumentation::measure_deterministic_work(|| {
            resources.read_access(&pointer, 4, &context).is_some()
        });
        assert!(found);
        samples.push(work);
    }
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 16),
        "an existing supplier walked pointer history: {samples:?}"
    );
}

/// A branch that registered one revision and then receives a later one, as
/// after a join. Returns the work of its first and second lookup.
fn missed_change_work(missed: u64, unrelated: u64, earlier: u64) -> [usize; 2] {
    let at = |id| Address::symbolic(Variable(988_000 + id));
    let owner = |id| {
        ResourceFact::own_memory(crate::kernel::test_terms::int32_width_range(
            at(id),
            0,
            4,
            1,
        ))
    };
    let receiver = PureFactContext::new()
        .assume_condition_field(StoredConditionTerm::address_equal(&at(0), &at(1)), true);
    let mut held = ResourceContext::new_with_equalities(&receiver).unchecked_with_fact(owner(1));
    for id in 0..unrelated {
        held = held.unchecked_with_fact(owner(1_000 + id));
    }
    for id in 0..earlier {
        let next = held.clone().unchecked_with_fact(owner(100_000 + id));
        next.publish_memory_changes_from(&held, &receiver);
        held = next;
    }
    // The changes are made on resources no graph follows.
    let mut later = held.clone();
    for id in 0..missed {
        later = later.unchecked_with_fact(owner(500_000 + id));
    }
    assert!(MemoryFrames::get(&receiver.equality_graph, &later.storage).is_none() || missed == 0);
    let sibling = receiver.clone();
    let lookup = || {
        let (found, work) = crate::instrumentation::measure_deterministic_work(|| {
            later.memory_write_range(&at(0), 4, &receiver).is_some()
        });
        assert!(found, "the branch lost memory owned under an equal name");
        work
    };
    let work = [lookup(), lookup()];
    assert!(
        MemoryFrames::get(&sibling.equality_graph, &later.storage).is_none() || missed == 0,
        "a lookup registered resources in another branch"
    );
    work
}

#[test]
fn a_lookup_applies_missed_changes_once() {
    let _session = crate::kernel::VerificationSession::enter();
    let missed = [4, 16, 64, 256].map(|n| missed_change_work(n, 4, 4));
    let unrelated = [4, 16, 64, 256].map(|n| missed_change_work(4, n, 4));
    let earlier = [4, 16, 64, 256].map(|n| missed_change_work(4, 4, n));
    assert!(
        missed
            .windows(2)
            .all(|pair| pair[1][0] <= 4 * pair[0][0] + 64),
        "work grew faster than the missed changes: {missed:?}"
    );
    for samples in [unrelated, earlier] {
        assert!(
            samples.iter().all(|work| work[0] <= samples[0][0] + 64),
            "catching up read unrelated or earlier changes: {samples:?}"
        );
    }
    for samples in [missed, unrelated, earlier] {
        assert!(
            samples.iter().all(|work| work[1] <= samples[0][1] + 64),
            "a second lookup caught up again: {samples:?}"
        );
    }
}

#[test]
fn a_lookup_of_an_unregistered_input_does_not_read_its_history() {
    let _session = crate::kernel::VerificationSession::enter();
    let at = |id| Address::symbolic(Variable(989_000 + id));
    let owner = |id| {
        ResourceFact::own_memory(crate::kernel::test_terms::int32_width_range(
            at(id),
            0,
            4,
            1,
        ))
    };
    let samples = [4u64, 16, 64, 256].map(|size| {
        let facts = PureFactContext::new()
            .assume_condition_field(StoredConditionTerm::address_equal(&at(0), &at(1)), true);
        let _registered =
            ResourceContext::new_with_equalities(&facts).unchecked_with_fact(owner(2));
        let mut other = ResourceContext::new();
        for id in 0..size {
            other = other.unchecked_with_fact(owner(1 + id));
        }
        crate::instrumentation::measure_deterministic_work(|| {
            assert!(other.memory_frame(&facts.equality_graph).is_none());
        })
        .1
    });
    assert!(
        samples.iter().all(|work| *work == samples[0]),
        "{samples:?}"
    );
}

fn opening_checkpoint_work(steps: u64, unrelated: u64) -> usize {
    let at = |id| Address::symbolic(Variable(987_000 + id));
    let mut base = PureFactContext::new();
    for i in 0..unrelated {
        base = base.assume_condition_field(
            StoredConditionTerm::address_equal(&at(1000 + 2 * i), &at(1001 + 2 * i)),
            true,
        );
    }
    let owner =
        ResourceFact::own_memory(crate::kernel::test_terms::int32_width_range(at(0), 0, 4, 1));
    let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
        for step in 0..steps {
            let caller = base.clone();
            let opening = caller.clone();
            opening
                .equality_graph
                .add_checked_read_equality(&at(2 + 2 * step), &at(3 + 2 * step));
            let resources = ResourceContext::new_with_equalities(&opening);
            resources.capture_empty_memory_input(&caller);
            // Body evaluation uses a temporary stronger context before it
            // publishes the constructed read equation back to the caller.
            let resources = resources
                .try_compose_into_valid_context_delaying_normalization(
                    [
                        owner.clone(),
                        ResourceFact::own_memory(crate::kernel::test_terms::int32_width_range(
                            at(0).offset_by_bytes(8),
                            0,
                            4,
                            1,
                        )),
                    ],
                    &opening,
                )
                .unwrap();
            caller
                .equality_graph
                .add_checked_read_equality(&at(2 + 2 * step), &at(3 + 2 * step));
            assert!(
                resources
                    .without_fact_incrementally(&owner, &caller)
                    .is_some()
            );
        }
    });
    work
}

#[test]
fn opening_checkpoints_ignore_unrelated_caller_equalities() {
    let samples = [0, 16, 64, 256].map(|unrelated| opening_checkpoint_work(4, unrelated));
    assert!(samples[0] > 0);
    assert!(
        samples.iter().all(|work| *work <= samples[0] + 64),
        "{samples:?}"
    );
}

#[test]
fn opening_checkpoints_scale_with_selected_exchanges() {
    let samples = [8, 16, 32, 64].map(|steps| opening_checkpoint_work(steps, 64));
    assert!(samples[0] > 0);
    assert!(
        samples.windows(2).all(|pair| pair[1] <= 2 * pair[0] + 64),
        "{samples:?}"
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.0s in the parallel gate"]
fn query_read_definition_merges_scale_with_changed_suppliers() {
    use crate::kernel::test_terms as t;
    fn work(count: u32, unrelated_count: u32, register_query: bool) -> usize {
        let _session = crate::kernel::VerificationSession::enter();
        let name = |point: &ProgramPoint, address: &Address| {
            Address::canonical_loaded_value(point, address)
        };
        let unrelated = Address::new(AddressBase::Temporary(989_810), AddressOffset::constant(0));
        let first = crate::kernel::intern_memory(
            SymbolicMemory::new().store(unrelated.clone(), crate::kernel::uint32(1u32)),
        );
        let first_state = crate::kernel::ExecutionState::new()
            .with_memory(first.memory().clone())
            .begin_function_entry_memory();
        let later_state = first_state.clone().with_memory(
            first_state
                .memory()
                .clone()
                .store(unrelated, crate::kernel::uint32(2u32)),
        );
        let first_point = first_state.program_point();
        let later_point = later_state.program_point();
        let facts = PureFactContext::new();
        let mut resources = ResourceContext::new_with_equalities(&facts);
        let mut pairs = Vec::new();
        for n in 0..count {
            let cell = Address::new(
                AddressBase::ExternalArgument,
                AddressOffset::constant(i64::from(n) * 16),
            );
            let named = name(&first_point, &cell);
            let read = Address::symbolic(Variable(989_900 + u64::from(n)));
            facts.register_pointer_read_at(&read, &later_point, &cell);
            assert_ne!(named, read, "the read-definition merge must be nontrivial");
            let own = |base, start, end| {
                ResourceFact::own_memory(t::int32_width_range(base, start, end, 8))
            };
            let left = own(read.clone(), t::int32_literal(0), t::int32_literal(1));
            let right = own(named.clone(), t::int32_literal(1), t::int32_literal(2));
            let extra = own(read.clone(), t::int32_literal(2), t::int32_literal(3));
            resources = resources
                .unchecked_with_fact(left.clone())
                .unchecked_with_fact(right.clone())
                .unchecked_with_fact(extra.clone());
            pairs.push((cell, named, read, left, right, extra));
        }
        for n in 0..unrelated_count {
            resources = resources.unchecked_with_fact(view(
                &Address::new(
                    AddressBase::Heap(990_000 + u64::from(n)),
                    AddressOffset::constant(0),
                ),
                0,
                8,
            ));
        }
        resources.admit_memory_input(&facts);
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for (cell, named, read, left, right, extra) in pairs {
                resources.advance_prepared_memory_equalities(&facts);
                let paired = resources
                    .memory_query_in_graph(&facts.equality_graph, MemoryQuery::Address(&named));
                assert_eq!(named, name(&later_point, &cell));
                if register_query {
                    assert!(paired.graph.are_equal(&named, &read));
                }
                resources = resources
                    .clone()
                    .without_exact_representation(&left)
                    .unwrap();
                resources = resources
                    .clone()
                    .without_exact_representation(&right)
                    .unwrap();
                resources = resources.without_exact_representation(&extra).unwrap();
                assert!(!resources.permits_memory_read(&read, 8, &facts));
            }
        });
        work
    }
    for register_query in [false, true] {
        let chain = [4, 8, 16, 32].map(|count| work(count, 16, register_query));
        assert!(chain[0] > 0);
        assert!(
            chain.windows(2).all(|pair| pair[1] <= pair[0] * 3),
            "{chain:?}"
        );
        let ambient = [0, 16, 64, 256].map(|count| work(4, count, register_query));
        assert!(
            ambient.iter().all(|work| *work <= ambient[0] + 64),
            "{ambient:?}"
        );
    }
}

#[test]
fn normalization_registers_only_changes_and_preserves_unrelated_positions() {
    use crate::instrumentation::memory_index;
    use crate::kernel::equality_graph::ADDRESS_CLASS_REGISTRATIONS;
    let samples = [4_u32, 16, 64].map(|size| {
        let _session = crate::kernel::VerificationSession::enter();
        let facts = PureFactContext::new();
        let base = Address::symbolic(Variable(859_195));
        let owner = |n: u32| ResourceFact::own_memory(int32_width_range(base.clone(), n, n + 4, 1));
        let input = ResourceContext::new_with_equalities(&facts)
            .unchecked_with_facts([owner(0), owner(4), owner(8)])
            .unchecked_with_facts((0..size).map(|i| owner(16 + i * 8)));
        let unchanged = input.occurrence(u64::from(size) + 2);
        let consumed = input.occurrence(0);
        let _ = memory_index::take();
        let before = ADDRESS_CLASS_REGISTRATIONS.get();
        let normalized = input.clone().normalized_without_discovery(&facts);
        let work = ADDRESS_CLASS_REGISTRATIONS.get() - before;
        assert!(memory_index::take().is_empty());
        assert_eq!(normalized.fact_count(), size as usize + 1);
        assert_eq!(normalized.occurrence(u64::from(size) + 2), unchanged);
        assert_ne!(normalized.occurrence(0), consumed);
        assert_eq!(input.occurrence(0), consumed);
        assert!(input.owned_fact_for_occurrence(consumed).is_some());
        assert!(normalized.owned_fact_for_occurrence(consumed).is_none());
        assert!(
            normalized
                .concrete_write_entries(&base, 12, &facts)
                .unwrap()
                .exact()
        );
        assert!(
            !input
                .concrete_write_entries(&base, 12, &facts)
                .is_some_and(|entries| entries.exact())
        );
        assert_eq!(normalized.changed_facts_since(&input).unwrap().len(), 4);
        work
    });
    crate::instrumentation::assert_constant_work(&samples);
}

/// Nothing was added to an empty input, so it has no registered revision to
/// look up. It still answers from its (empty) index and does not walk the
/// aliases of the pointer it is asked about.
#[test]
fn an_empty_input_is_searched_without_walking_aliases() {
    let samples = [4u64, 16, 64].map(|size| {
        let _session = crate::kernel::VerificationSession::enter();
        let base = Address::symbolic(Variable(871_000));
        let alias = |i: u64| Address::symbolic(Variable(871_001 + i));
        let facts = (0..size).fold(PureFactContext::new(), |facts, i| {
            facts.assume_condition_field(StoredConditionTerm::address_equal(&base, &alias(i)), true)
        });
        let boxed = |pointer: Address| {
            ResourceFact::own_composite(
                "boxed".into(),
                vec![crate::kernel::test_terms::int32_pointer(pointer)],
            )
        };
        let empty = ResourceContext::new_with_equalities(&facts);
        // Register the queried address before measuring the lookup.
        let wanted = boxed(base.clone());
        assert!(
            empty
                .direct_match_candidates_for(&wanted, &facts)
                .is_empty()
        );
        let (found, work) = crate::instrumentation::measure_deterministic_work(|| {
            empty.direct_match_candidates_for(&wanted, &facts).len()
        });
        assert_eq!(found, 0);
        // An owner added later is a candidate under an equal name.
        let held = boxed(alias(size - 1));
        let context = empty.unchecked_with_fact(held.clone());
        assert_eq!(
            context.direct_match_candidates_for(&wanted, &facts),
            [&held]
        );
        work
    });
    assert!(
        samples.iter().all(|work| *work == samples[0]),
        "a lookup in an empty input walked aliases: {samples:?}"
    );
}

/// Opening a resource states its body as a composition fact. The body was
/// prepared on another fork, and its addresses must still answer under an
/// equal name. Later compositions file only what changed.
#[test]
fn an_admitted_composition_answers_under_an_equal_name() {
    let mut samples = Vec::new();
    for size in [4u64, 32, 256] {
        let base = Address::symbolic(Variable(991_000));
        let alias = Address::symbolic(Variable(991_001));
        let own = |address: Address| {
            ResourceFact::own_memory(crate::kernel::test_terms::int32_width_range(
                address, 0, 4, 1,
            ))
        };
        let initial = PureFactContext::new();
        let producer = initial.clone();
        let receiver = initial.assume_condition_field(
            StoredConditionTerm::address_equal(&base.clone(), &alias.clone()),
            true,
        );
        let mut body =
            ResourceContext::new_with_equalities(&producer).unchecked_with_fact(own(base.clone()));
        for i in 0..size {
            body = body.unchecked_with_fact(own(Address::symbolic(Variable(991_100 + i))));
        }
        let mut facts = receiver.assume_proposition(Proposition::ResourceComposition(body.clone()));
        let spelling = |facts: &PureFactContext| {
            facts
                .composition_object_resources
                .memory_address_spelling(&alias, facts)
        };
        assert_eq!(spelling(&facts), Some(base.clone()));
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            for i in 0..8 {
                body = body
                    .clone()
                    .unchecked_with_fact(own(Address::symbolic(Variable(991_900 + i))));
                facts = facts
                    .clone()
                    .assume_proposition(Proposition::ResourceComposition(body.clone()));
                assert_eq!(spelling(&facts), Some(base.clone()));
            }
        });
        samples.push(work);
    }
    assert!(
        samples[2] <= samples[0] + samples[0] / 4,
        "a later composition filed the earlier ones again: {samples:?}"
    );
}

/// A sibling's first composition can contain many unrelated shape facts.
/// Only the new memory input belongs in the receiver's address projection.
#[test]
fn the_first_foreign_address_ignores_non_memory_resources() {
    use crate::instrumentation::memory_index::{Site, take};
    let base = Address::symbolic(Variable(990_000));
    let alias = Address::symbolic(Variable(990_001));
    let mut samples = Vec::new();
    for size in [4, 32, 256] {
        let producer = PureFactContext::new();
        let receiver = PureFactContext::new()
            .assume_condition_field(StoredConditionTerm::address_equal(&base, &alias), true);
        let source = ResourceContext::new_with_equalities(&producer)
            .unchecked_with_facts(
                (0..size).map(|i| ResourceFact::own_token(format!("unrelated_{i}"), vec![])),
            )
            .unchecked_with_fact(ResourceFact::own_memory(int32_width_range(
                base.clone(),
                0,
                4,
                1,
            )));
        let mut evidence = ObjectEvidenceSources::default();
        let _ = take();
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            evidence.admit(&mut source.admission_changes(), &receiver.equality_graph);
        });
        let counts = take();
        assert_eq!(counts[&Site::Input].items, 1);
        assert!(!counts.contains_key(&Site::Query));
        assert_eq!(
            evidence.memory_address_spelling(&alias, &receiver),
            Some(base.clone())
        );
        samples.push(work);
    }
    assert!(samples[2] <= 2 * samples[0], "{samples:?}");
}

/// Each opened body is filed once in the graph that receives it. The work
/// follows the bodies, not a composition the context already held.
#[test]
fn opened_bodies_are_filed_once_beside_an_unrelated_composition() {
    let own = |id: u64| {
        ResourceFact::own_memory(crate::kernel::test_terms::int32_width_range(
            Address::symbolic(Variable(id)),
            0,
            4,
            1,
        ))
    };
    let body = |first: u64, parts: u64, producer: &PureFactContext| {
        let body = ResourceContext::new_with_equalities(producer)
            .unchecked_with_facts((0..parts).map(|i| own(first + i)));
        Proposition::ResourceComposition(body)
    };
    let work = |held: u64, opened: u64, parts: u64| {
        let producer = PureFactContext::new();
        let alias = Address::symbolic(Variable(993_000));
        let mut facts = producer
            .clone()
            .assume_proposition(body(994_000, held, &producer))
            .assume_condition_field(
                StoredConditionTerm::address_equal(
                    &Address::symbolic(Variable(997_000)),
                    &alias.clone(),
                ),
                true,
            );
        let bodies = (0..opened)
            .map(|i| body(997_000 + i * 1_000, parts, &producer))
            .collect::<Vec<_>>();
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            for body in bodies {
                facts = facts.clone().assume_proposition(body);
            }
        });
        assert_eq!(
            facts
                .composition_object_resources
                .memory_address_spelling(&alias, &facts),
            Some(Address::symbolic(Variable(997_000)))
        );
        work
    };
    // The held index is a persistent map, whose depth changes the work by a
    // few units per body. A visit of its parts would cost 64 times more.
    let held = [32, 256, 2048].map(|held| work(held, 8, 2));
    assert!(
        held[2] <= held[0] * 2,
        "opening a body visited the held composition: {held:?}"
    );
    let opened = [8, 16, 32].map(|opened| work(4, opened, 2));
    assert!(
        opened[2] <= opened[0] * 5,
        "later bodies filed the earlier ones again: {opened:?}"
    );
    let parts = [16, 64, 256].map(|parts| work(4, 1, parts));
    assert!(
        // Linear, with the depth of the ordered indexes that hold the parts.
        parts[2] <= parts[0] * 32,
        "one body costs more than its parts: {parts:?}"
    );
}
