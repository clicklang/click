// Scaling tests of `src/kernel/primitives/memory_equality_index/symbolic.rs` (module `tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 6.0s CPU in an unoptimized kernel test build"]
fn prepared_footprint_lookup_is_read_only() {
    use crate::kernel::equality_graph::ADDRESS_CLASS_REGISTRATIONS;
    for same_base in [true, false] {
        let samples = [16u64, 64, 256, 1024].map(|size| {
            let facts = PureFactContext::new();
            let graph = &facts.equality_graph;
            let base = Address::symbolic(Variable(912_000));
            let at = |base: &Address, n| range(base, int32_literal(0), int32_var(Variable(n)));
            let wanted = at(&base, 910_001);
            let missing = at(&base, 910_002);
            let held = ResourceFact::own_memory(wanted.clone());
            let others = (0..size).map(|i| {
                let other = if same_base {
                    base.clone()
                } else {
                    Address::symbolic(Variable(913_000 + i))
                };
                ResourceFact::view_memory(at(&other, 915_000 + i))
            });
            let resources = ResourceContext::new_with_equalities(&facts)
                .unchecked_with_facts(std::iter::once(held).chain(others));
            let ((queries, prepare), prepare_maps) =
                crate::persistent::measure_persistent_work(|| {
                    crate::instrumentation::measure_deterministic_work(|| {
                        [&wanted, &missing].map(|r| MemoryQuery::Footprint(r).register(graph))
                    })
                });
            let index = resources.current_memory_index(graph).unwrap();
            let graph = &index.graph;
            let inputs = graph.input_key();
            let cursor = graph.class_cursor();
            let nodes = graph.term_count();
            let registrations = ADDRESS_CLASS_REGISTRATIONS.with(|n| n.get());
            let (((), lookup), lookup_maps) = crate::persistent::measure_persistent_work(|| {
                crate::instrumentation::measure_deterministic_work(|| {
                    let [hit, miss] = queries.map(|q| q.resolve(graph).footprint.unwrap());
                    for _ in 0..2 {
                        assert_eq!(
                            index.symbolic.footprint_entries(hit, false).unwrap().len(),
                            1
                        );
                        assert!(index.symbolic.footprint_entries(miss, false).is_none());
                    }
                })
            });
            assert_eq!(registrations, ADDRESS_CLASS_REGISTRATIONS.with(|n| n.get()));
            assert_eq!(nodes, graph.term_count());
            assert_eq!(cursor, graph.class_cursor());
            assert!(inputs == graph.input_key());
            [prepare, prepare_maps, lookup, lookup_maps]
        });
        for sample in &samples {
            for (cost, initial) in sample.iter().zip(samples[0]) {
                assert!(
                    *cost <= 2 * initial + 64,
                    "same_base={same_base}, {samples:?}"
                );
            }
        }
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.8s in the parallel gate"]
fn symbolic_footprint_selection_does_not_scan_same_base_ranges() {
    let base = Address::symbolic(Variable(920_000));
    let alias = Address::symbolic(Variable(920_001));
    let n = int32_var(Variable(920_002));
    let empty = PureFactContext::new();
    let facts = empty.clone().assume_condition_field(
        StoredConditionTerm::address_equal(&base.clone(), &alias.clone()),
        true,
    );
    let mut samples = Vec::new();
    for size in [16u64, 64, 256, 1024] {
        let held = ResourceFact::view_memory(range(&base, int32_literal(0), n.clone()));
        let mut resources =
            ResourceContext::new_with_equalities(&facts).unchecked_with_fact(held.clone());
        for i in 0..size {
            let end = int32_var(Variable(921_000 + i));
            resources = resources.unchecked_with_fact(ResourceFact::view_memory(range(
                &base,
                int32_literal(0),
                end,
            )));
        }
        let required = range(&alias, int32_literal(0), n.clone());
        let supplier = resources.occurrences_for_fact(&held)[0];
        let (((), work), persistent) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                assert_eq!(
                    resources.symbolic_range_read_supported(&required, &facts, None),
                    Some(true)
                );
                let uncertain = range(&alias, int32_literal(0), int32_var(Variable(950_000)));
                assert_eq!(
                    resources.symbolic_range_read_supported(&uncertain, &facts, None),
                    None
                );
                assert_eq!(
                    resources.symbolic_range_read_supported(&required, &facts, Some(supplier)),
                    Some(true)
                );
            })
        });
        samples.push((size, work, persistent));
    }
    assert!(
        samples
            .iter()
            .all(|(_, work, _)| *work <= samples[0].1 * 2 + 64),
        "supplier search: {samples:?}"
    );
    assert!(
        samples
            .iter()
            .all(|(_, _, work)| *work <= samples[0].2 * 4 + 512),
        "deep/linear index lookup: {samples:?}"
    );
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.7s in the parallel gate"]
fn symbolic_byte_read_consumer_refuses_ambiguous_suppliers_without_search() {
    let base = Address::symbolic(Variable(960_000));
    let alias = Address::symbolic(Variable(960_001));
    let n = int32_var(Variable(960_002));
    let m = int32_var(Variable(960_003));
    let empty = PureFactContext::new();
    let facts = empty
        .clone()
        .assume_condition_field(
            StoredConditionTerm::address_equal(&base.clone(), &alias.clone()),
            true,
        )
        .assume_condition_field(signed_less_equal(int32_literal(0), m.clone()), true)
        .assume_condition_field(signed_less_equal(m.clone(), n.clone()), true);
    let mut samples = Vec::new();
    for size in [16u64, 64, 256, 1024] {
        let held = ResourceFact::view_memory(range(&base, int32_literal(0), n.clone()));
        let mut resources = ResourceContext::new_with_equalities(&facts).unchecked_with_fact(held);
        for i in 0..size {
            resources = resources.unchecked_with_fact(ResourceFact::view_memory(range(
                &base,
                int32_literal(0),
                int32_var(Variable(961_000 + i)),
            )));
        }
        let (((), work), persistent) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                assert!(crate::kernel::resource_context_has_symbolic_range_read(
                    &resources, &alias, &n, &facts,
                ));
                // m <= n can validate a selected supplier, but cannot choose
                // one by testing every range in an ambiguous start bucket.
                assert!(!crate::kernel::resource_context_has_symbolic_range_read(
                    &resources, &alias, &m, &facts,
                ));
            })
        });
        samples.push((size, work, persistent));
    }
    assert!(
        samples
            .iter()
            .all(|(_, work, _)| *work <= samples[0].1 * 2 + 64),
        "symbolic byte consumer searched suppliers: {samples:?}"
    );
    assert!(
        samples
            .iter()
            .all(|(_, _, work)| *work <= samples[0].2 * 4 + 512),
        "symbolic byte consumer scanned persistent inputs: {samples:?}"
    );
}

/// Selecting the piece beside a window at a symbolic index is two ordered
/// lookups. Other pieces at the same index, pieces at other indices of the
/// same block, and other blocks do not add work.
#[test]
fn owner_beside_a_symbolic_window_ignores_other_pieces() {
    let (mut hits, mut misses) = (Vec::new(), Vec::new());
    for size in [16u64, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let base = Address::symbolic(Variable(960_000));
        let index = int32_var(Variable(960_001));
        let at = |index: &KernelTerm, distance: u64| {
            folded_add(index.clone(), int32_literal(distance as u32))
        };
        let facts = PureFactContext::new()
            .assume_condition_field(signed_less_equal(int32_literal(0), index.clone()), true)
            .assume_condition_field(signed_less_than(index.clone(), int32_literal(4)), true);
        let own = |base: &Address, start, end| {
            ResourceFact::own_memory(int32_width_range(base.clone(), start, end, 4))
        };
        let mut held = ResourceContext::new_with_equalities(&facts);
        for i in 0..size {
            let other = int32_var(Variable(961_000 + i));
            let block = Address::symbolic(Variable(962_000 + i));
            // Every third cell from `index + 1`, one far piece at another
            // index, and the same edge in another block.
            for piece in [
                own(&base, at(&index, 3 * i + 1), at(&index, 3 * i + 2)),
                own(&base, at(&other, 1), at(&other, 2)),
                own(&block, at(&index, 1), at(&index, 2)),
            ] {
                held = held.unchecked_with_fact(piece);
            }
        }
        let window =
            int32_width_range(base.clone(), index.clone(), at(&index, 1), 4).start_pointer();
        let cell = |start| {
            ResourceFact::view_memory(int32_width_range(
                window.clone(),
                int32_literal(start),
                int32_literal(start + 1),
                4,
            ))
        };
        // Admit the queries' own addresses, then measure steady queries.
        for (start, found, samples) in [(1, true, &mut hits), (2, false, &mut misses)] {
            let required = cell(start);
            let query = || {
                held.directly_supporting_owned_entry(&required, &facts)
                    .is_some()
            };
            assert_eq!(query(), found, "cell {start} of {size}");
            let (_, work) = crate::instrumentation::measure_deterministic_work(query);
            samples.push(work);
        }
    }
    for samples in [&hits, &misses] {
        assert!(
            samples.iter().all(|work| *work <= samples[0] * 2 + 64),
            "hits {hits:?}, misses {misses:?}"
        );
    }
}

/// Taking a member of `a[i]` out of an array of structs, and joining the array
/// again from the pieces, follows only the pieces of that array. Members taken
/// at other indices and in other blocks do not add work.
#[test]
fn a_struct_split_at_a_symbolic_index_ignores_other_pieces() {
    let (mut splits, mut joins) = (Vec::new(), Vec::new());
    for size in [16u64, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let base = Address::symbolic(Variable(963_000));
        let index = int32_var(Variable(963_001));
        let facts = PureFactContext::new()
            .assume_condition_field(signed_less_equal(int32_literal(0), index.clone()), true)
            .assume_condition_field(signed_less_than(index.clone(), int32_literal(4)), true);
        let at = |base: &Address, index: &KernelTerm| {
            int32_width_range(base.clone(), index.clone(), index.clone(), 20).start_pointer()
        };
        let bytes = |element: &Address, start, end| {
            let range = [start, end].map(int32_literal);
            let [start, end] = range;
            ResourceFact::own_memory(int32_width_range(element.clone(), start, end, 1))
        };
        let array = ResourceFact::own_memory(int32_width_range(
            base.clone(),
            int32_literal(0),
            int32_literal(4),
            20,
        ));
        let mut held =
            ResourceContext::new_with_equalities(&facts).unchecked_with_fact(array.clone());
        for i in 0..size {
            let other = int32_var(Variable(964_000 + i));
            let block = Address::symbolic(Variable(965_000 + i));
            for element in [at(&base, &other), at(&block, &index)] {
                for (start, end) in [(0, 4), (4, 20)] {
                    held = held.unchecked_with_fact(bytes(&element, start, end));
                }
            }
        }
        let member = bytes(&at(&base, &index), 4, 20);
        let split = || {
            held.clone()
                .without_fact_incrementally(&member, &facts)
                .expect("the member is held")
        };
        // Admit the queries' own addresses, then measure steady ones.
        split();
        let (rest, work) = crate::instrumentation::measure_deterministic_work(split);
        splits.push(work);
        let pieces = rest.unchecked_with_fact(member.clone());
        let join = || {
            pieces
                .clone()
                .without_fact_incrementally(&array, &facts)
                .is_some()
        };
        assert!(join(), "{size} other pieces");
        let (_, work) = crate::instrumentation::measure_deterministic_work(join);
        joins.push(work);
    }
    for samples in [&splits, &joins] {
        assert!(
            samples.iter().all(|work| *work <= samples[0] * 2 + 64),
            "splits {splits:?}, joins {joins:?}"
        );
    }
}
