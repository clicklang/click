// Scaling tests of `src/kernel/equality_graph.rs` (module `tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;
use crate::kernel::test_terms as roots;

#[test]
fn wide_borrow_alignment_retains_both_index_widths_without_alias_scans() {
    let mut samples = Vec::new();
    for size in [16_u64, 64, 256, 1024] {
        let mut graph = EqualityGraph::default();
        let bytes = Address::new(
            AddressBase::ExternalArgument,
            crate::kernel::test_terms::scale_int32_root(index(999_200), 1),
        );
        let base = Address::new(
            AddressBase::ExternalArgument,
            crate::kernel::test_terms::scale_int32_root(index(999_201), 1),
        );
        let computed = base.offset_by_elements(
            crate::kernel::MachineOperandView::Shared(&index(999_202)),
            1,
        );
        let wide = bytes.offset_by_typed_elements(
            crate::kernel::MachineOperandView::Shared(&index(999_203)),
            1,
            true,
            true,
        );
        assert!(graph.add_offset_equality(&computed.offset, &wide.offset));
        assert_eq!(graph.additive_address(&computed), Some(computed.clone()));
        assert_eq!(graph.wide_additive_address(&computed), Some(wide.clone()));
        for item in 0..size {
            let alias = Address::symbolic(Variable(1_100_000 + item));
            assert!(graph.add_equality(&alias, &computed));
        }
        let cursor = Address::symbolic(Variable(1_100_000 + size - 1));
        let (((aligned, lane), work), map_work) =
            crate::persistent::measure_persistent_work(|| {
                crate::instrumentation::measure_deterministic_work(|| {
                    (
                        graph.pointer_at_base_with_wide_index(&cursor, &bytes),
                        graph.pointer_at_base_with_wide_index(&cursor.offset_by_bytes(1), &bytes),
                    )
                })
            });
        assert_eq!(lane, Some(wide.offset_by_bytes(1)));
        assert_eq!(aligned, Some(wide));
        samples.push((size, work, map_work));
    }
    assert!(
        samples[3].1 <= samples[0].1 * 2 + 32,
        "wide alignment scanned the address class: {samples:?}"
    );
    assert!(
        samples[3].2 <= samples[0].2 * 3 + 128,
        "wide alignment map work scanned the address class: {samples:?}"
    );
}

// `q + 12` with `q = p + 4` is restated from `p` through the one spelling the
// class of `q` retains, however many other names and places the graph holds.
#[test]
fn a_constant_step_is_restated_without_alias_scans() {
    let mut samples = Vec::new();
    for size in [16_u64, 64, 256, 1024] {
        let mut graph = EqualityGraph::default();
        let external = |id| {
            Address::new(
                AddressBase::ExternalArgument,
                crate::kernel::test_terms::scale_int32_root(index(id), 1),
            )
        };
        let (base, other) = (external(999_301), external(999_302));
        assert!(graph.add_offset_equality(&other.offset, &base.offset_by_bytes(4).offset));
        for item in 0..size {
            let alias = external(1_100_000 + item);
            assert!(graph.add_offset_equality(&alias.offset, &other.offset));
            let elsewhere = external(1_200_000 + item);
            let step = u32::try_from(item).expect("small step") + 1;
            assert!(graph.add_offset_equality(
                &external(1_300_000 + item).offset,
                &elsewhere.offset_by_bytes(step).offset,
            ));
        }
        let query = external(1_100_000 + size - 1).offset_by_bytes(12);
        let ((aligned, work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                graph.pointer_at_base(&query, &base)
            })
        });
        assert_eq!(aligned, Some(base.offset_by_bytes(16)));
        samples.push((size, work, map_work));
    }
    assert!(
        samples[3].1 <= samples[0].1 * 2 + 32,
        "restating a constant step scanned the graph: {samples:?}"
    );
    assert!(
        samples[3].2 <= samples[0].2 * 3 + 128,
        "restating a constant step scanned the graph's maps: {samples:?}"
    );
}

// Pointers each stated one step after the next are followed a fixed number of
// steps, whatever the length of the chain or its number of other names.
#[test]
fn a_chain_of_constant_steps_is_followed_a_fixed_way() {
    let mut samples = Vec::new();
    for size in [16_u64, 64, 256, 1024] {
        let mut graph = EqualityGraph::default();
        let external = |id| {
            Address::new(
                AddressBase::ExternalArgument,
                crate::kernel::test_terms::scale_int32_root(index(id), 1),
            )
        };
        let link = |position| external(1_100_000 + position);
        for position in 0..size {
            assert!(graph.add_offset_equality(
                &link(position).offset,
                &link(position + 1).offset_by_bytes(4).offset,
            ));
            assert!(graph.add_offset_equality(
                &external(1_200_000 + position).offset,
                &link(position).offset,
            ));
        }
        let last = external(1_200_000 + size - 1);
        let ((near, far, work), map_work) = crate::persistent::measure_persistent_work(|| {
            let ((near, far), work) = crate::instrumentation::measure_deterministic_work(|| {
                (
                    graph.pointer_at_base(&external(1_200_000 + size - 3), &last),
                    graph.constant_gap(&external(1_200_000), &last),
                )
            });
            (near, far, work)
        });
        assert_eq!(near, Some(last.offset_by_bytes(8)));
        assert_eq!(far, None);
        samples.push((size, work, map_work));
    }
    assert!(
        samples[3].1 <= samples[0].1 * 2 + 32,
        "following constant steps scanned the chain: {samples:?}"
    );
    assert!(
        samples[3].2 <= samples[0].2 * 3 + 128,
        "following constant steps scanned the graph's maps: {samples:?}"
    );
}

// Every pointer equality query registers both addresses. Repeating a
// query reuses the registered address nodes: it neither grows the graph
// nor renormalizes and recloses the offsets, so its work is a fraction of
// the first query's and linear in the offsets it reinterns.
#[test]
fn repeated_address_queries_reuse_registered_addresses() {
    let mut costs = Vec::new();
    for size in [8u64, 32, 128] {
        let mut graph = EqualityGraph::default();
        assert!(graph.add_equality(&at(symbolic(1), 0), &at(symbolic(2), 16)));
        // An unrelated offset equality enables registered comparisons.
        graph.add_int32_equality(&index(1), &index(2));
        // Distinct indices give the sides different affine forms, so the
        // query reaches address registration, whose normal form of each
        // offset is a fresh flattened term.
        let offset = |first: u64| {
            (0..size).fold(AddressOffset::constant(0), |sum, item| {
                AddressOffset::raw_add(
                    sum,
                    crate::kernel::test_terms::scaled_int32_root(index(first + item), 4),
                )
            })
        };
        let left = Address::new(symbolic(1), offset(1_000));
        let right = Address::new(symbolic(2), offset(5_000));
        let (first, first_work) =
            crate::instrumentation::measure_deterministic_work(|| graph.are_equal(&left, &right));
        let nodes = graph
            .state
            .lock()
            .expect("equality graph")
            .terms
            .node_count();
        let (repeated, repeated_work) =
            crate::instrumentation::measure_deterministic_work(|| graph.are_equal(&left, &right));
        assert_eq!(first, repeated);
        assert_eq!(
            graph
                .state
                .lock()
                .expect("equality graph")
                .terms
                .node_count(),
            nodes,
            "a repeated query must not register new nodes"
        );
        // Reinterning the raw offsets is about half the first query;
        // renormalizing and reinterning both normal forms would be more.
        assert!(
            repeated_work * 5 <= first_work * 3,
            "repeated {repeated_work}, first {first_work}"
        );
        costs.push((size, repeated_work));
    }
    for pair in costs.windows(2) {
        let ((small, small_work), (large, large_work)) = (pair[0], pair[1]);
        assert!(
            large_work <= small_work * (large / small) as usize * 2,
            "{costs:?}"
        );
    }
}

#[test]
fn reading_one_class_merge_does_not_walk_the_shared_history() {
    let samples = [16_u64, 64, 256]
        .into_iter()
        .map(|size| {
            let mut graph = EqualityGraph::default();
            for block in 1..size {
                assert!(
                    graph.add_equality(&at(symbolic(50_000), 0), &at(symbolic(50_000 + block), 0),)
                );
            }
            let parent = graph.clone();
            assert!(graph.add_equality(&at(symbolic(50_000), 0), &at(symbolic(50_000 + size), 0),));
            let mut sibling = parent.clone();
            sibling.add_equality(&at(symbolic(60_000), 0), &at(symbolic(60_001), 0));
            let (mismatch, mismatch_work) =
                crate::instrumentation::measure_deterministic_work(|| {
                    graph.pointer_merges_since(&sibling)
                });
            assert!(mismatch.is_none());
            assert_eq!(mismatch_work, 0, "sibling check walked the shared prefix");
            let (merges, work) = crate::instrumentation::measure_deterministic_work(|| {
                graph.pointer_merges_since(&parent).unwrap()
            });
            assert_eq!(merges.len(), 1);
            (size, work)
        })
        .collect::<Vec<_>>();
    assert!(
        samples.iter().all(|(_, work)| *work == samples[0].1),
        "one merge delta grew with the shared prefix: {samples:?}"
    );
}

#[test]
fn same_block_pointer_premise_chains_have_indexed_work() {
    for size in [16u64, 64, 256, 1024] {
        let block = symbolic(11_030);
        let offset = |i| AddressOffset::variable(Variable(20_000 + i));
        let mut graph = EqualityGraph::default();
        let (_, insertion_work) = crate::instrumentation::measure_deterministic_work(|| {
            for i in 0..size {
                assert!(graph.add_equality(
                    &at_offset(block.clone(), offset(i)),
                    &at_offset(block.clone(), offset(i + 1)),
                ));
            }
        });
        assert!(
            insertion_work <= 128 * size as usize,
            "size={size}, insertion work={insertion_work}"
        );
        let (equal, query_work) = crate::instrumentation::measure_deterministic_work(|| {
            graph.are_offsets_equal(&offset(0).clone(), &offset(size).clone())
        });
        assert!(equal);
        assert!(query_work < 64, "size={size}, query work={query_work}");
    }
}

#[test]
fn equal_base_offset_queries_ignore_unrelated_class_members() {
    for size in [16u64, 64, 256, 1024] {
        let x = AddressOffset::variable(Variable(11_050));
        let y = AddressOffset::variable(Variable(11_051));
        let mut graph = EqualityGraph::default();
        for i in 0..size {
            graph.add_equality(&at(symbolic(30_000 + i), 0), &at(symbolic(30_001 + i), 0));
        }
        graph.add_offset_equality(&x.clone(), &y.clone());
        let left = at_offset(symbolic(30_000), x.clone());
        let right = at_offset(symbolic(30_000 + size), y.clone());
        let (equal, work) =
            crate::instrumentation::measure_deterministic_work(|| graph.are_equal(&left, &right));
        assert!(equal);
        assert!(work < 64, "size={size}, work={work}");
        let (equal, map_work) =
            crate::persistent::measure_persistent_work(|| graph.are_equal(&left, &right));
        assert!(equal);
        assert!(
            map_work < 64 * (size.ilog2() as usize + 1),
            "size={size}, map work={map_work}"
        );
    }
}

#[test]
fn pointer_transitivity_recovers_same_block_offsets() {
    let offset = |id| crate::kernel::test_terms::scaled_int32_root(index(id), 4);
    for reverse in [false, true] {
        let mut samples = Vec::new();
        for size in [8u64, 32, 128, 512] {
            let x = at_offset(AddressBase::ExternalArgument, offset(960_000));
            let y = at_offset(AddressBase::ExternalArgument, offset(960_001));
            let z = at(symbolic(960_002), 0);
            let mut graph = EqualityGraph::default();
            for id in 0..size {
                graph.add_equality(
                    &at_offset(
                        symbolic(961_000 + id),
                        AddressOffset::variable(Variable(963_000 + id)),
                    ),
                    &z,
                );
            }
            if reverse {
                graph.add_equality(&z, &y);
            } else {
                graph.add_equality(&x, &z);
            }
            let sibling = graph.clone();
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                if reverse {
                    graph.add_equality(&x, &z);
                } else {
                    graph.add_equality(&z, &y);
                }
            });
            // A new non-affine offset relation can invalidate affine
            // completeness for the registered dependent addresses once.
            assert!(work <= 16 * size as usize + 512, "size={size}, work={work}");
            let (_, query_work) = crate::instrumentation::measure_deterministic_work(|| {
                assert!(graph.are_offsets_equal(&x.offset, &y.offset));
                assert!(graph.are_equal(&x, &y));
                assert!(!graph.are_equal(&x, &y.offset_by_bytes(1)));
            });
            samples.push(query_work);
            assert!(!sibling.are_offsets_equal(&x.offset, &y.offset));
            assert!(!sibling.are_equal(&x, &y));
        }
        assert!(
            samples.iter().all(|work| *work <= samples[0] + 40),
            "reverse={reverse}, query work={samples:?}"
        );
    }
    // Equal addresses from different blocks do not equate their offsets.
    let mut graph = EqualityGraph::default();
    graph.add_equality(&at(symbolic(962_000), 4), &at(symbolic(962_001), 8));
    assert!(!graph.are_offsets_equal(
        &AddressOffset::constant(4).clone(),
        &AddressOffset::constant(8).clone()
    ));
}

#[test]
fn mixed_pointer_queries_do_not_walk_growing_offset_classes() {
    for size in [8u64, 32, 128, 512] {
        let offset = |i| AddressOffset::variable(Variable(940_000 + i));
        let x = at_offset(AddressBase::ExternalArgument, offset(0));
        let y = at_offset(AddressBase::ExternalArgument, offset(size));
        let z = at(symbolic(950_000), 0);
        let mut graph = EqualityGraph::default();
        let (_, construction) = crate::instrumentation::measure_deterministic_work(|| {
            for i in 1..size {
                graph.add_offset_equality(&offset(i).clone(), &offset(i + 1).clone());
            }
            graph.add_equality(&y, &z);
            graph.add_equality(&z, &Address::null());
        });
        assert!(
            construction < 128 * size as usize,
            "size={size}, work={construction}"
        );
        assert!(!graph.are_equal(&x, &Address::null()));
        let sibling = graph.clone();
        let mut branch = graph.clone();
        let (_, query) = crate::instrumentation::measure_deterministic_work(|| {
            branch.add_offset_equality(&offset(0).clone(), &offset(1).clone());
            assert!(branch.are_equal(&x, &Address::null()));
            assert!(branch.are_equal(&Address::null(), &x));
        });
        assert!(query < 128, "size={size}, work={query}");
        assert!(!graph.are_equal(&x, &Address::null()));
        assert!(!sibling.are_equal(&x, &Address::null()));
    }
}

#[test]
fn constant_displacement_queries_ignore_unrelated_class_members() {
    for size in [16u64, 64, 256, 1024] {
        let a = symbolic(40_000);
        let b = symbolic(40_001);
        let x = AddressOffset::variable(Variable(11_070));
        let y = AddressOffset::variable(Variable(11_071));
        let mut graph = EqualityGraph::default();
        graph.add_equality(&at(a.clone(), 0), &at(b.clone(), 8));
        for i in 1..size {
            graph.add_equality(&at(symbolic(40_000 + i), 0), &at(symbolic(40_001 + i), 0));
        }
        graph.add_offset_equality(
            &(AddressOffset::add(x.clone(), AddressOffset::constant(8))).clone(),
            &y.clone(),
        );
        let left = at_offset(a, x);
        let right = at_offset(symbolic(40_000 + size), y);
        let (equal, work) =
            crate::instrumentation::measure_deterministic_work(|| graph.are_equal(&left, &right));
        assert!(equal);
        assert!(work < 96, "size={size}, work={work}");
        let (equal, map_work) =
            crate::persistent::measure_persistent_work(|| graph.are_equal(&left, &right));
        assert!(equal);
        assert!(
            map_work < 96 * (size.ilog2() as usize + 1),
            "size={size}, map work={map_work}"
        );
    }
}

#[test]
fn same_block_pointer_queries_scale_with_registered_offset_classes() {
    for size in [16u64, 64, 256, 1024] {
        let base = symbolic(11_020);
        let mut graph = EqualityGraph::default();
        for id in 0..size {
            graph.add_int32_equality(&index(id), &index(id + 1));
        }
        let first = at_offset(
            base.clone(),
            crate::kernel::test_terms::scale_int32_root(index(0), 4),
        );
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            for id in 1..=size {
                let other = at_offset(
                    base.clone(),
                    crate::kernel::test_terms::scale_int32_root(index(id), 4),
                );
                assert!(graph.are_equal(&first, &other));
            }
        });
        assert!(work < 200 * size as usize, "size={size}, work={work}");
    }
}

#[test]
fn local_slot_alias_lookup_skips_unrelated_opaque_class_members() {
    let mut work = Vec::new();
    for size in [4u64, 16, 64] {
        let mut graph = EqualityGraph::default();
        let base = at(AddressBase::ExternalArgument, 0);
        for id in 0..size {
            graph.add_equality(&base, &at(symbolic(10_000 + id), 0));
        }
        for name in ["local:first", "local:second", "global:other"] {
            graph.add_equality(&base, &at(name.into(), 8));
        }
        for query in [base.clone(), at("local:first".into(), 12)] {
            let mut expected = graph
                .pointer_spellings(&query)
                .into_iter()
                .map(|pointer| pointer.base.clone())
                .filter(|block| block.starts_with("local:"))
                .collect::<Vec<_>>();
            let (mut actual, units) = crate::instrumentation::measure_deterministic_work(|| {
                graph.local_slot_alias_blocks(&query)
            });
            expected.sort();
            actual.sort();
            assert_eq!(actual, expected);
            if query == base {
                work.push(units);
            }
        }
    }
    assert!(work.iter().all(|units| *units <= work[0] + 64), "{work:?}");
}

// A displaced-pointer goal must discover its typed read dependencies without
// needing an earlier full-pointer query. A late address equality invalidates
// earlier misses.
#[test]
fn offset_queries_retain_typed_read_definitions_and_keep_blocks_distinct() {
    let memory = crate::kernel::intern_memory(SymbolicMemory::new());
    let p = at(symbolic(919_001), 0);
    let q = at(symbolic(919_002), 0);
    let site = crate::kernel::ProgramPoint::starting_at(memory.memory());
    let variable = |address: &Address| {
        crate::kernel::load_variable_for_cell_with_origin(
            &site,
            address,
            crate::kernel::LoadKind::Int32,
            8,
            &site,
        )
    };
    let xv = variable(&p);
    let yv = variable(&q);
    let x = Address::loaded_from_operand(roots::view(&roots::uint64_var(xv))).unwrap();
    let y = Address::loaded_from_operand(roots::view(&roots::uint64_var(yv))).unwrap();
    // A typed read is named by its defining state and address, not by
    // its storage block or a scaled offset.
    for (value, address) in [(&x, &p), (&y, &q)] {
        let read = value.as_loaded_value().expect("a typed pointer read");
        assert_eq!(&read.defining_address, address);
        assert_eq!(read.point.seen_memory().arena_id(), memory.arena_id());
        assert_eq!(read.displacement, AddressOffset::constant(0));
    }
    let mut graph = EqualityGraph::default();
    let sibling = graph.clone();
    // Warm displaced-query misses before the address equality arrives. The
    // late equality must invalidate them.
    for _ in 0..2 {
        assert!(!graph.are_equal(&x.offset_by_bytes(8), &y.offset_by_bytes(8)));
    }
    graph.add_equality(&p, &q);
    // Ask about a displaced pointer before any undisplaced query.
    assert!(graph.are_equal(&x.offset_by_bytes(8), &y.offset_by_bytes(8)));
    assert!(graph.are_equal(&x, &y));
    assert!(!graph.are_equal(&x.offset_by_bytes(8), &y.offset_by_bytes(16)));
    assert!(!sibling.are_equal(&x, &y));
    assert!(!sibling.are_equal(&x.offset_by_bytes(8), &y.offset_by_bytes(8)));
    // A scalar-indexed address beside the same load is not the read.
    assert!(!graph.are_equal(
        &x,
        &Address::new(
            AddressBase::ExternalArgument,
            crate::kernel::test_terms::int32_var_offset(yv, 4)
        )
    ));
    // New unrelated definitions must not make rediscovery visit more than
    // these two selected operands.
    for size in [16u64, 64, 256, 1024] {
        for i in 0..size {
            let address = at(symbolic(920_000 + i), 0);
            let value = Address::loaded_value_at(&site, &address);
            graph.register_pointer_read_definition_at(&value, &site, &address);
        }
        let ((equal, work), map_work) = crate::persistent::measure_persistent_work(|| {
            crate::instrumentation::measure_deterministic_work(|| {
                graph.are_equal(&x.offset_by_bytes(16), &y.offset_by_bytes(16))
            })
        });
        assert!(equal);
        assert!(work < 200, "size={size}, work={work}");
        assert!(
            map_work < 512 * (size.ilog2() as usize + 1),
            "size={size}, map work={map_work}"
        );
    }
    // The read's displacement does not transfer to unrelated blocks.
    assert!(!graph.are_equal(
        &at_offset(symbolic(919_003), x.offset_by_bytes(8).offset.clone()),
        &at_offset(symbolic(919_004), y.offset_by_bytes(8).offset.clone())
    ));
}

/// Load congruence for one query visits only the classed loads of the
/// queried load's own state: the work is the same beside 16 or 256
/// classed loads read from other states.
#[test]
fn load_congruence_work_ignores_classed_loads_of_other_states() {
    let name = |memory: &crate::kernel::SharedMemory, address: Address| {
        AddressBase::Symbolic(crate::kernel::load_variable_for_cell_with_origin(
            &crate::kernel::ProgramPoint::starting_at((memory).memory()),
            &address,
            crate::kernel::LoadKind::Int32,
            8,
            &crate::kernel::ProgramPoint::starting_at((memory).memory()),
        ))
    };
    let mut costs = Vec::new();
    for unrelated in [16u64, 64, 256] {
        let mut classes = EqualityGraph::default();
        for index in 0..unrelated {
            let memory = crate::kernel::intern_memory(
                crate::kernel::SymbolicMemory::new()
                    .with_block(symbolic(70_000 + index), 16)
                    .store(
                        at(symbolic(70_000 + index), 0),
                        crate::kernel::test_terms::int32_literal_value(index as u32),
                    ),
            );
            let loaded = name(&memory, at(symbolic(70_000 + index), 0));
            classes.add_equality(&at(loaded, 0), &at(symbolic(80_000 + index), 0));
        }
        let memory = crate::kernel::intern_memory(
            crate::kernel::SymbolicMemory::new().with_block(symbolic(90_000), 16),
        );
        classes.add_equality(&at(symbolic(90_001), 0), &at(symbolic(90_002), 0));
        let left = name(&memory, at(symbolic(90_001), 0));
        let right = name(&memory, at(symbolic(90_002), 0));
        let (equal, work) = crate::instrumentation::measure_deterministic_work(|| {
            classes.are_equal(&at(left.clone(), 8), &at(right.clone(), 8))
        });
        assert!(equal);
        costs.push(work);
    }
    assert!(costs.windows(2).all(|pair| pair[0] == pair[1]), "{costs:?}");
}

#[test]
fn same_state_load_queries_ignore_unrelated_applications() {
    let memory = crate::kernel::intern_memory(SymbolicMemory::new().with_block(symbolic(501), 16));
    let p = at(symbolic(502), 0);
    let q = at(symbolic(503), 0);
    let left = named_load(&memory, &p);
    let right = named_load(&memory, &q);
    let mut costs = Vec::new();
    for size in [16, 64, 256, 1024] {
        let mut classes = EqualityGraph::default();
        for i in 0..size {
            let load = named_load(&memory, &at(symbolic(100_000 + i), 0));
            classes.add_equality(&load, &at(symbolic(200_000 + i), 0));
        }
        classes.add_equality(&p, &q);
        let (equal, work) =
            crate::instrumentation::measure_deterministic_work(|| classes.are_equal(&left, &right));
        assert!(equal);
        costs.push(work);
        let (equal, map_work) =
            crate::persistent::measure_persistent_work(|| classes.are_equal(&left, &right));
        assert!(equal);
        assert!(
            map_work < 32 * (size.ilog2() as usize + 1),
            "size={size}, map work={map_work}"
        );
    }
    assert!(costs.windows(2).all(|pair| pair[0] == pair[1]), "{costs:?}");
}

#[test]
fn late_merges_and_repeated_queries_have_near_linear_total_work() {
    let memory = crate::kernel::intern_memory(SymbolicMemory::new().with_block(symbolic(601), 16));
    for size in [16u64, 64, 256, 1024] {
        let left = at(symbolic(602), 0);
        let right = at(symbolic(603), 0);
        let mut classes = EqualityGraph::default();
        let mut pairs = Vec::new();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for i in 0..size {
                let a = named_load(&memory, &at(left.base.clone(), i as i64 * 8));
                let b = named_load(&memory, &at(right.base.clone(), i as i64 * 8));
                assert!(!classes.are_equal(&a, &b));
                pairs.push((a, b));
            }
            classes.add_equality(&left, &right);
            for (a, b) in &pairs {
                assert!(classes.are_equal(a, b));
            }
        });
        assert!(
            work <= 128 * size as usize,
            "size={size}, total work={work}"
        );
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.0s in the parallel gate"]
fn late_typed_load_merges_scale_with_existing_storage_relative_bridges() {
    let point = crate::kernel::ProgramPoint::starting_at(&SymbolicMemory::new());
    let mut costs = Vec::new();
    for size in [4u64, 16, 64, 256] {
        let mut graph = EqualityGraph::default();
        let mut pairs = Vec::new();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for i in 0..size {
                let p = at(symbolic(810_000 + i), 0);
                let q = at(symbolic(820_000 + i), 0);
                let old_value = |address: &Address| {
                    Address::loaded_from_operand(roots::view(&roots::uint64_var(
                        crate::kernel::load_variable_for_cell_with_origin(
                            &point,
                            address,
                            crate::kernel::LoadKind::Int32,
                            8,
                            &point,
                        ),
                    )))
                    .unwrap()
                };
                let left = old_value(&p);
                let right = old_value(&q);
                graph.add_equality(&left, &Address::loaded_value_at(&point, &p));
                graph.add_equality(&right, &Address::loaded_value_at(&point, &q));
                graph.add_equality(&p, &q);
                pairs.push((left, right));
            }
            for (left, right) in &pairs {
                assert!(graph.are_equal(left, right));
            }
        });
        costs.push(work);
    }
    // Read applications now include complete address terms. Check growth
    // across sizes rather than the old affine-only operation constant.
    assert!(
        costs.windows(2).all(|pair| pair[1] <= 5 * pair[0]),
        "{costs:?}"
    );
}

#[test]
fn branch_merges_do_not_reindex_the_large_shared_prefix() {
    let memory = crate::kernel::intern_memory(SymbolicMemory::new().with_block(symbolic(701), 16));
    let root = at(symbolic(702), 0);
    let mut costs = Vec::new();
    for size in [16u64, 64, 256, 1024] {
        let mut trunk = EqualityGraph::default();
        for i in 0..size {
            let load = named_load(&memory, &at(root.base.clone(), i as i64 * 8));
            trunk.add_equality(&load, &at(symbolic(300_000 + i), 0));
        }
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for i in 0..16 {
                let mut branch = trunk.clone();
                let alias = at(symbolic(400_000 + i), 0);
                branch.add_equality(&root, &alias);
                assert!(branch.are_equal(&root, &alias));
            }
        });
        costs.push(work);
    }
    assert!(costs.windows(2).all(|pair| pair[0] == pair[1]), "{costs:?}");
}

#[test]
fn separation_equality_query_uses_offset_classes_without_walking_aliases() {
    for size in [16u64, 64, 256, 1024] {
        let offset = |i| AddressOffset::variable(Variable(500_000 + i));
        let mut context = PureFactContext::new();
        for i in 0..size {
            context = context.assume_condition_field(
                StoredConditionTerm::address_offset_equal(&offset(i), &offset(i + 1)),
                true,
            );
        }
        let left = at_offset(symbolic(499_999), offset(0));
        let right = at_offset(symbolic(499_999), offset(size));
        let (equal, work) = crate::instrumentation::measure_deterministic_work(|| {
            context.pointers_proven_equal_ignoring_memory_separation(&left, &right)
        });
        assert!(equal);
        assert!(work < 64, "size={size}, work={work}");
    }
}

#[test]
fn affine_input_normalization_is_linear_in_its_explicit_syntax() {
    for size in [16u64, 64, 256, 1024] {
        let mut input = AddressOffset::constant(0);
        for i in 0..size {
            input = AddressOffset::raw_add(input, AddressOffset::variable(Variable(900_000 + i)));
        }
        let (form, work) = crate::instrumentation::measure_deterministic_work(|| {
            AffineOffset::of(&input).unwrap()
        });
        assert_eq!(form.terms.len(), size as usize);
        assert_eq!(work, 2 * size as usize + 1);
    }
}

/// Relabelling work along a chain of `n` equalities is `O(n log n)`:
/// union by size moves each block at most `log2 n` times. Joining two
/// balanced halves repeatedly is the worst case for relabelling.
#[test]
fn relabelling_work_is_n_log_n_across_sizes() {
    for exponent in [6u32, 8, 10, 12] {
        let n = 1u64 << exponent;
        let (classes, work) = crate::instrumentation::measure_deterministic_work(|| {
            let mut classes = EqualityGraph::default();
            let mut width = 1;
            while width < n {
                let mut start = 0;
                while start + width < n {
                    classes.add_equality(&at(symbolic(start), 0), &at(symbolic(start + width), 0));
                    start += 2 * width;
                }
                width *= 2;
            }
            classes
        });
        assert!(classes.are_equal(&at(symbolic(0), 0), &at(symbolic(n - 1), 0)));
        let bound = 16 * n * u64::from(exponent);
        assert!(
            work as u64 <= bound,
            "n = {n}: relabelled {work} blocks, above 16 n log2 n = {bound}"
        );
        // Balanced joins move a whole class each time, so the charge for
        // the moved members beyond the first is visible, not constant.
        assert!(work as u64 >= n / 2, "n = {n}: only {work} units charged");
    }
}

#[test]
fn pointer_fact_source_order_queries_ignore_unrelated_admissions() {
    let mut observed = Vec::new();
    for size in [16, 64, 256, 1024] {
        let graph = EqualityGraph::default();
        let mut target = None;
        for id in 0..size {
            let domain = crate::kernel::Pointer::new(
                Address::symbolic(Variable(9_000_000 + id)),
                crate::kernel::ProgramType::Int32.ptr(),
            );
            let fact = std::sync::Arc::new(crate::kernel::ExecutionPureFact::certified(
                domain
                    .opaque_coverage_fact(&crate::kernel::test_terms::int32_literal_range(
                        at(symbolic(987_100 + id), 0),
                        0,
                        1,
                    ))
                    .expect("coverage names the opaque domain"),
            ));
            if id == 0 {
                target = Some((domain.bounds_owner().unwrap().clone(), fact));
            } else {
                graph.admit_pointer_fact(&fact);
            }
        }
        let (origin, fact) = target.unwrap();
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            let fork = graph.clone();
            assert!(fork.subobject_coverage_facts(&origin).is_empty());
            fork.admit_pointer_fact(&fact);
            assert_eq!(
                fork.subobject_coverage_facts(&origin),
                vec![fact.proposition().clone()]
            );
            assert!(graph.subobject_coverage_facts(&origin).is_empty());
            assert_eq!(
                fork.clone().subobject_coverage_facts(&origin),
                vec![fact.proposition().clone()]
            );
        });
        observed.push(work);
    }
    assert!(observed[0] > 0);
    assert!(
        observed.iter().all(|work| *work == observed[0]),
        "{observed:?}"
    );
}

#[test]
fn block_coverage_queries_ignore_unrelated_admissions() {
    let observed = [16, 64, 256, 1024].map(|size| {
        let graph = EqualityGraph::default();
        let mut target = None;
        for id in 0..size {
            let start = Address::symbolic(Variable(9_100_000 + id));
            let view =
                crate::kernel::Pointer::new(start.clone(), crate::kernel::ProgramType::Int32.ptr())
                    .with_root_bounds();
            let fact = std::sync::Arc::new(crate::kernel::ExecutionPureFact::certified(
                view.block_coverage_fact(&crate::kernel::test_terms::int32_literal_range(
                    start.clone(),
                    0,
                    1,
                ))
                .expect("a byte view covers its held range"),
            ));
            graph.admit_pointer_fact(&fact);
            if id == 0 {
                target = Some((start, fact));
            }
        }
        let (start, fact) = target.unwrap();
        let (facts, work) = crate::instrumentation::measure_deterministic_work(|| {
            // A held byte range is no evidence for a member's own bounds.
            assert!(graph.subobject_coverage_facts(&start).is_empty());
            graph.block_coverage_facts(&start, &start, &start)
        });
        assert_eq!(facts, vec![fact.proposition().clone()]);
        work
    });
    assert!(
        observed.iter().all(|work| *work <= observed[0] + 16),
        "{observed:?}"
    );
}

/// A numeric operand keyed at the other signedness of its own width is the
/// observation of its erased root: the same atom the typed twin keys to,
/// built without the twin, and the typed reading only when its root is read.
/// A conditional or match root retypes its arms and keeps the memoized twin,
/// so its first keying is linear in its depth and its second is constant;
/// an operator over a deep conditional is keyed in constant work.
#[test]
fn same_width_numeric_operands_key_their_erased_root_without_a_typed_reading() {
    use crate::kernel::{
        KernelMatchArm, KernelTermImport, MachineBinaryOp, MachineOperandView,
        PureFunctionArgument, SharedMachineIntegerTerm,
    };
    let unsigned = MachineIntegerType::UInt32;
    let signed = MachineIntegerType::Int32;
    let program = KernelType::Program(unsigned.program_type());
    for size in [8_usize, 32, 128] {
        let _session = crate::kernel::VerificationSession::enter();
        let leaf = KernelTerm::variable(program.clone(), Variable(1_210_000));
        let mut chain = leaf.clone();
        for _ in 0..size {
            chain = KernelTerm::arithmetic_binary(
                unsigned,
                MachineBinaryOp::Add,
                [chain.clone(), chain],
            )
            .unwrap();
        }
        let guard = KernelTermImport::default().stored_condition(
            &crate::kernel::test_terms::root_condition::unsigned_less_equal(
                crate::kernel::test_terms::int32_var(Variable(1_210_001)),
                crate::kernel::test_terms::int32_var(Variable(1_210_002)),
            ),
        );
        let mut conditional = leaf.clone();
        for _ in 0..size {
            conditional = KernelTerm::machine_if_shared(
                unsigned,
                [guard.clone(), conditional.clone(), conditional],
            );
        }
        let scrutinee = KernelTermImport::default().argument(&PureFunctionArgument::algebraic(
            crate::kernel::KernelMatch::test_scrutinee(vec![]),
        ));
        let mut matched = leaf.clone();
        for _ in 0..size {
            let arm = KernelMatchArm {
                variant: "Arm".into(),
                binding_names: Default::default(),
                bindings: vec![],
            };
            matched = crate::kernel::KernelMatch::fixture(
                program.clone(),
                scrutinee.clone(),
                vec![(arm, matched)],
            )
            .unwrap()
            .into_term();
        }
        let over_conditional = KernelTerm::arithmetic_binary(
            unsigned,
            MachineBinaryOp::Add,
            [conditional.clone(), leaf.clone()],
        )
        .unwrap();
        for (root, erased) in [
            (&chain, true),
            (&over_conditional, true),
            (&conditional, false),
            (&matched, false),
        ] {
            let (first, first_work) = crate::instrumentation::measure_deterministic_work(|| {
                MachineAtom::from_numeric_operand(signed, MachineOperandView::Shared(root))
            });
            let (second, second_work) = crate::instrumentation::measure_deterministic_work(|| {
                MachineAtom::from_numeric_operand(signed, MachineOperandView::Shared(root))
            });
            assert_eq!(first, second);
            assert!(second_work <= 16, "size={size}, work={second_work}");
            if erased {
                // Keyed in constant work, and no typed reading is built.
                assert!(first_work <= 16, "size={size}, work={first_work}");
                assert!(!first.0.built_same_width_reading());
            } else {
                assert!(
                    first_work <= 4 * (size + 1),
                    "size={size}, work={first_work}"
                );
            }
            // The twin keys to the same observation, and reading the
            // observation's root builds exactly that twin.
            let twin = root.with_machine_observation_type(signed);
            let typed = SharedMachineIntegerTerm::observe_shared(signed, twin.clone()).unwrap();
            assert_eq!(first.0.id(), typed.id());
            assert_eq!(first.0.shared_operand(), Some(&twin));
            // Width-changing keys keep the twin path.
            let wide = MachineAtom::from_numeric_operand(
                MachineIntegerType::Int64,
                MachineOperandView::Shared(root),
            );
            assert!(!wide.0.built_same_width_reading());
            assert_ne!(wide.0.id(), first.0.id());
        }
    }
}
