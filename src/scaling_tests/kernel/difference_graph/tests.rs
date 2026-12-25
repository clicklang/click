// Scaling tests of `src/kernel/difference_graph/tests.rs`: deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;
use crate::kernel::test_terms as roots;
use crate::kernel::{CompareRelation, MachineIntegerType};

/// Inserting a fact and answering a question cost the same beside 16 to
/// 1,024 unrelated bounded values: a constant is not a node, so their
/// bounds never join the component the fact or question touches.
#[test]
fn work_is_independent_of_unrelated_bounded_values() {
    let (i, n) = (super::variable(0), super::variable(1));
    let mut samples = Vec::new();
    for size in [16, 64, 256, 1024] {
        let mut graph = DifferenceGraph::new();
        for index in 0..size {
            let other = super::variable(10 + index);
            graph.assume_stored_condition(&super::le(&super::constant(0), &other), true);
            graph.assume_stored_condition(&super::lt(&other, &super::constant(4)), true);
        }
        graph.assume_stored_condition(&super::le(&super::constant(0), &i), true);
        let (_, insert) = graph_work(|| graph.assume_stored_condition(&super::lt(&i, &n), true));
        let (answer, query) =
            graph_work(|| graph.decide_stored(&super::lt(&i, &super::constant(4))));
        assert_eq!(answer, None);
        let (answer, path) = graph_work(|| graph.decide_stored(&super::le(&i, &n)));
        assert_eq!(answer, Some(true));
        samples.push((insert, query, path));
    }
    assert!(
        samples.windows(2).all(|pair| pair[0] == pair[1]),
        "graph work should not grow with unrelated values: {samples:?}"
    );
    eprintln!(
        "difference graph (insert, bound query, path query) work at 16/64/256/1024: {samples:?}"
    );
}

/// A `uint32` order's nodes are paired with their words' `Int32` nodes, so
/// beside 64 to 512 values with unsigned bounds of their own and signed
/// bounds by a shared hub, an unsigned fact, an unsigned question, and a
/// signed question the pairing answers cost the same: the pairing links one
/// word's two nodes and nothing else, and a bound on the hub follows at most
/// `EDGE_LIMIT` of its edges.
#[test]
fn unsigned_work_is_flat_beside_values_bounded_by_its_hub() {
    let (i, n) = (super::variable(0), super::variable(1));
    let unbounded_divisor = super::variable(2);
    let unsigned_lt = |a: &KernelTerm, b: &KernelTerm| {
        roots::conditions::unsigned_less_than(a.clone(), b.clone())
    };
    let mut samples = Vec::new();
    for size in [64, 128, 512] {
        let mut graph = DifferenceGraph::new();
        for index in 0..size {
            let other = super::variable(10 + index);
            graph.assume_stored_condition(&unsigned_lt(&other, &super::constant(4)), true);
            graph.assume_stored_condition(&super::lt(&other, &n), true);
            graph.assume_stored_condition(&unsigned_lt(&other, &unbounded_divisor), true);
        }
        graph.assume_stored_condition(&unsigned_lt(&n, &super::constant(1000)), true);
        let (_, insert) = graph_work(|| graph.assume_stored_condition(&unsigned_lt(&i, &n), true));
        let (answer, unsigned) =
            graph_work(|| graph.decide_stored(&unsigned_lt(&i, &super::constant(1000))));
        assert_eq!(answer, Some(true));
        let (answer, signed) =
            graph_work(|| graph.decide_stored(&super::le(&super::constant(0), &i)));
        assert_eq!(answer, Some(true));
        // Every extra value also supplies a strict unsigned predecessor of
        // this divisor. Equality uses its maintained bound, not those edges.
        let (answer, nonzero) = graph_work(|| {
            graph.decide_stored(&roots::conditions::uint32_equal(
                unbounded_divisor.clone(),
                super::constant(0),
            ))
        });
        assert_eq!(answer, Some(false));
        let (answer, widened) = graph_work(|| {
            graph.decide_stored(&roots::conditions::uint64_less_than(
                roots::legacy_cast(crate::kernel::MachineCastSpelling::UInt64From32, i.clone()),
                roots::uint64_literal(1000),
            ))
        });
        assert_eq!(answer, Some(true));
        let (answer, masked) = graph_work(|| {
            graph.decide_stored(&roots::conditions::uint64_less_than(
                roots::legacy_cast(
                    crate::kernel::MachineCastSpelling::UInt64From32,
                    roots::binary(
                        crate::kernel::MachineIntegerType::UInt32,
                        crate::kernel::MachineBinaryOp::BitwiseAnd,
                        unbounded_divisor.clone(),
                        roots::uint32_literal(1),
                    ),
                ),
                roots::uint64_literal(2),
            ))
        });
        assert_eq!(answer, Some(true));
        let (answer, selected_slot) = graph_work(|| {
            let mut selected = graph.clone();
            use crate::kernel::{
                MachineIntegerType::{UInt32, UInt64},
                test_terms as t,
            };
            let masked = t::binary(
                UInt32,
                crate::kernel::MachineBinaryOp::BitwiseAnd,
                t::machine_variable(UInt32, crate::kernel::Variable(91_002)),
                t::uint32_literal(1),
            );
            let offset = t::scaled_int64_root(
                t::machine_cast_spelled(
                    crate::kernel::MachineCastSpelling::UInt64From32,
                    UInt32,
                    UInt64,
                    masked,
                ),
                8,
                true,
            );
            selected.assume_stored_condition(
                &StoredConditionTerm::address_offset_equal(
                    &offset.clone(),
                    &AddressOffset::constant(0),
                ),
                false,
            );
            selected.decide_stored(&StoredConditionTerm::address_offset_equal(
                &offset,
                &AddressOffset::constant(8),
            ))
        });
        assert_eq!(answer, Some(true));
        samples.push((
            insert,
            unsigned,
            signed,
            nonzero,
            widened,
            masked,
            selected_slot,
        ));
    }
    assert!(
        samples.windows(2).all(|pair| pair[0] == pair[1]),
        "unsigned graph work should not grow with unrelated values: {samples:?}"
    );
}

/// Equating a fresh name to a value names that value's node, so a value
/// with 16 to 256 names is still one node: each equality costs the same,
/// and a bound on the value reaches every name.
#[test]
fn many_names_for_one_value_stay_one_node() {
    let root = super::variable(0);
    let mut samples = Vec::new();
    for size in [16, 64, 256] {
        let mut graph = graph(&[
            (super::le(&super::constant(0), &root), true),
            (super::le(&root, &super::constant(100)), true),
        ]);
        let mut last = 0;
        for index in 0..size {
            let alias = super::variable(1 + index);
            let ((), work) = graph_work(|| {
                graph.assume_stored_condition(&super::int32_equal(&root, &alias), true);
            });
            last = work;
            assert_eq!(
                graph.decide_stored(&super::lt(&alias, &super::constant(101))),
                Some(true)
            );
        }
        samples.push(last);
    }
    assert!(
        samples.windows(2).all(|pair| pair[0] == pair[1]),
        "an equality's work should not grow with the value's other names: {samples:?}"
    );
}

/// Facts about `x + 1`, `x + 2`, ... once `x`'s bounds rule out wrapping
/// are facts about `x`'s node, so a later bound on `x` does not walk one edge
/// pair per offset. Publishing a call's ensures charged two units per such
/// unrelated ambient fact before.
#[test]
fn offsets_of_a_bounded_value_share_its_node() {
    let root = super::variable(0);
    let mut samples = Vec::new();
    for size in [16, 64, 256] {
        let mut graph = graph(&[
            (super::le(&super::constant(0), &root), true),
            (super::le(&root, &super::constant(1000)), true),
        ]);
        for index in 0..size {
            graph.assume_stored_condition(
                &super::le(&super::constant(index), &super::plus(&root, index)),
                true,
            );
        }
        let ((), work) = graph_work(|| {
            graph.assume_stored_condition(&super::lt(&super::constant(0), &root), true);
        });
        assert_eq!(
            graph.decide_stored(&super::lt(
                &super::constant(size),
                &super::plus(&root, size)
            )),
            Some(true)
        );
        samples.push(work);
    }
    assert!(
        samples.windows(2).all(|pair| pair[0] == pair[1]),
        "a bound's work should not grow with the value's offsets: {samples:?}"
    );
}

/// A value many others are bounded by (an array length `n` with
/// `v_i <= n` for 64 to 4,096 values) is a hub: a new bound on it, a
/// question about it, and a question about one dependent cost the same at
/// every size. Insertion pushes a bound a bounded distance and a query
/// pulls one bounded hop, so a dependent still reads its hub's bound.
#[test]
fn a_bound_on_a_shared_value_costs_the_same_beside_any_number_of_dependents() {
    let n = super::variable(0);
    let mut samples = Vec::new();
    for size in [64, 256, 1024, 4096] {
        let mut graph = DifferenceGraph::new();
        for index in 0..size {
            graph.assume_stored_condition(&super::le(&super::variable(10 + index), &n), true);
        }
        let (_, insert) = graph_work(|| {
            graph.assume_stored_condition(&super::le(&n, &super::constant(10)), true)
        });
        let first = super::variable(10);
        let (answer, dependent) =
            graph_work(|| graph.decide_stored(&super::le(&first, &super::constant(10))));
        assert_eq!(answer, Some(true));
        let (answer, hub) =
            graph_work(|| graph.decide_stored(&super::le(&n, &super::constant(10))));
        assert_eq!(answer, Some(true));
        let (_, joined) =
            graph_work(|| graph.assume_stored_condition(&super::lt(&super::variable(5), &n), true));
        samples.push((insert, dependent, hub, joined));
    }
    assert!(
        samples.windows(2).all(|pair| pair[0] == pair[1]),
        "work on a shared value should not grow with its dependents: {samples:?}"
    );
}

/// A bound on one converted word that settles its operand's sign costs the
/// same beside 64 to 4,096 other conversions waiting on that operand: it
/// reads its own link, and the operand's new bound visits a bounded number.
#[test]
fn settling_one_conversion_costs_the_same_beside_any_number_that_wait() {
    let x = super::variable(0);
    let format = MachineIntegerType::UInt64;
    let tested = |offset: i32, relation, bits| {
        let wide = super::cast(
            crate::kernel::MachineCastSpelling::UInt64FromInt32,
            &super::plus(&x, -offset),
        );
        super::written(format, relation, &wide, &super::word(format, bits))
    };
    let mut samples = Vec::new();
    for size in [64, 256, 1024, 4096] {
        let mut graph = DifferenceGraph::new();
        graph.assume_stored_condition(&super::le(&super::constant(0), &x), true);
        for offset in 1..=size {
            graph.assume_stored_condition(&tested(offset, CompareRelation::Equal, 7), false);
        }
        let (_, settled) = graph_work(|| {
            graph.assume_stored_condition(&tested(size, CompareRelation::Equal, 3), true)
        });
        let (answer, query) =
            graph_work(|| graph.decide_stored(&super::le(&super::constant(size), &x)));
        assert_eq!(answer, Some(true));
        samples.push((settled, query));
    }
    assert!(
        samples.windows(2).all(|pair| pair[0] == pair[1]),
        "settling a conversion should not grow with the others that wait: {samples:?}"
    );
}

/// Written bounds must remain available beyond the graph walk's edge cap.
/// Both directions and strictness use only the selected edge, not its hub.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.4s multi-domain high-degree bound scaling"]
fn written_order_queries_are_flat_beside_a_high_degree_bound() {
    let order = |domain, strict, left: &KernelTerm, right: &KernelTerm| {
        crate::kernel::StoredConditionTerm::written_machine_comparison(
            match domain {
                Domain::Int32 => MachineIntegerType::Int32,
                Domain::Int64 => MachineIntegerType::Int64,
                Domain::UInt64 => MachineIntegerType::UInt64,
                Domain::UInt32 => MachineIntegerType::UInt32,
                Domain::Narrow(format) => format,
            },
            if strict {
                CompareRelation::LessThan
            } else {
                CompareRelation::LessEqual
            },
            [
                crate::kernel::MachineOperandView::Shared(left),
                crate::kernel::MachineOperandView::Shared(right),
            ],
        )
    };
    for domain in [Domain::Int32, Domain::Int64, Domain::UInt64, Domain::UInt32] {
        for strict in [false, true] {
            let mut samples = Vec::new();
            for size in [16, 33, 64, 256, 1024] {
                let length = super::variable(0);
                let mut graph = DifferenceGraph::new();
                for index in 0..size {
                    graph.assume_stored_condition(
                        &order(domain, strict, &super::variable(1 + index), &length),
                        true,
                    );
                }
                let mut work = Vec::new();
                for index in [0, size / 2, size - 1] {
                    let index = super::variable(1 + index);
                    let (answer, cost) =
                        graph_work(|| graph.decide_stored(&order(domain, strict, &index, &length)));
                    assert_eq!(answer, Some(true), "{domain:?}, {strict}, {size}");
                    work.push(cost);
                    let (answer, cost) = graph_work(|| {
                        graph.decide_stored(&order(domain, !strict, &length, &index))
                    });
                    assert_eq!(answer, Some(false), "{domain:?}, {strict}, {size}");
                    work.push(cost);
                    if !strict {
                        assert_eq!(
                            graph.decide_stored(&order(domain, true, &index, &length)),
                            None,
                            "a non-strict premise cannot establish a strict bound"
                        );
                    }
                }
                samples.push(work);
            }
            assert!(
                samples.windows(2).all(|pair| pair[0] == pair[1]),
                "{domain:?}, {strict}: {samples:?}"
            );
        }
    }
}

/// A 32-bit order of σ(x), the sign cast, reads `x`'s nodes (rule K1):
/// beside 16 to 1,024 unrelated bounded values it decides what the same
/// order of `x` decides, at the same work, so the read-through adds no
/// node and no search.
#[test]
fn an_order_of_a_sign_cast_costs_what_the_order_of_its_word_costs() {
    let (i, n) = (super::variable(0), super::variable(1));
    let cast =
        |source, destination| roots::machine_cast(source, destination, typed_variable(source, 0));
    let order = |format, left: KernelTerm| {
        crate::kernel::StoredConditionTerm::written_machine_comparison(
            format,
            CompareRelation::LessEqual,
            [
                crate::kernel::MachineOperandView::Shared(&left),
                crate::kernel::MachineOperandView::Shared(&n),
            ],
        )
    };
    let mut samples = Vec::new();
    for size in [16, 64, 256, 1024] {
        let mut graph = DifferenceGraph::new();
        for index in 0..size {
            let other = super::variable(10 + index);
            graph.assume_stored_condition(&super::le(&super::constant(0), &other), true);
            graph.assume_stored_condition(&super::lt(&other, &super::constant(4)), true);
        }
        graph.assume_stored_condition(&super::le(&super::constant(0), &i), true);
        graph.assume_stored_condition(&super::lt(&i, &n), true);
        let mut work = Vec::new();
        for (format, source, destination) in [
            (
                MachineIntegerType::Int32,
                MachineIntegerType::UInt32,
                MachineIntegerType::Int32,
            ),
            (
                MachineIntegerType::UInt32,
                MachineIntegerType::Int32,
                MachineIntegerType::UInt32,
            ),
        ] {
            let plain_order = order(format, i.clone());
            let cast_order = order(format, cast(source, destination));
            // Both spellings start with the same retained operand cache.
            let plain_graph = graph.clone();
            let cast_graph = graph.clone();
            let (plain, plain_work) = graph_work(|| plain_graph.decide_stored(&plain_order));
            let (cast, cast_work) = graph_work(|| cast_graph.decide_stored(&cast_order));
            assert_eq!(plain, Some(true), "{format:?}, {size}");
            assert_eq!(cast, Some(true), "{format:?}, {size}");
            assert_eq!(cast_work, plain_work, "{format:?}, {size}");
            work.push(cast_work);
        }
        samples.push(work);
    }
    assert!(
        samples.windows(2).all(|pair| pair[0] == pair[1]),
        "work should not grow with unrelated values: {samples:?}"
    );
}

/// A `uint32` constant bound is its word's `Constant` (rule K1): an order
/// against it decides as against the `Constant`, at the same work, however
/// many unrelated bounded values the graph holds.
#[test]
fn an_order_against_a_uint32_constant_costs_what_its_word_costs() {
    let i = super::variable(0);
    let order = |format, right: KernelTerm| {
        crate::kernel::StoredConditionTerm::written_machine_comparison(
            format,
            CompareRelation::LessThan,
            [
                crate::kernel::MachineOperandView::Shared(&i),
                crate::kernel::MachineOperandView::Shared(&right),
            ],
        )
    };
    let mut samples = Vec::new();
    for size in [16, 64, 256, 1024] {
        let mut graph = DifferenceGraph::new();
        for index in 0..size {
            let other = super::variable(10 + index);
            graph.assume_stored_condition(&super::le(&super::constant(0), &other), true);
            graph.assume_stored_condition(&super::lt(&other, &super::constant(4)), true);
        }
        graph.assume_stored_condition(&super::le(&super::constant(0), &i), true);
        graph.assume_stored_condition(&super::lt(&i, &super::constant(4)), true);
        let mut work = Vec::new();
        for format in [MachineIntegerType::Int32, MachineIntegerType::UInt32] {
            for bits in [8u32, 4_000_000_000] {
                let word_order = order(format, roots::int32_literal(bits));
                let formatted_order = order(format, roots::uint32_literal(bits));
                // Both spellings start with the same retained operand cache.
                let word_graph = graph.clone();
                let formatted_graph = graph.clone();
                let (word, word_work) = graph_work(|| word_graph.decide_stored(&word_order));
                let (formatted, formatted_work) =
                    graph_work(|| formatted_graph.decide_stored(&formatted_order));
                let expected = Some(format == MachineIntegerType::UInt32 || bits == 8);
                assert_eq!(formatted, expected, "{format:?} {bits}, {size}");
                assert_eq!(word, expected, "{format:?} {bits}, {size}");
                assert_eq!(formatted_work, word_work, "{format:?} {bits}, {size}");
                work.push(formatted_work);
            }
        }
        samples.push(work);
    }
    assert!(
        samples.windows(2).all(|pair| pair[0] == pair[1]),
        "work should not grow with unrelated values: {samples:?}"
    );
}

#[test]
fn retained_rounding_bounds_follow_the_dividend_chain_linearly() {
    use crate::kernel::{KernelTerm, KernelTermExport, MachineOperandView as V};
    let mut samples = Vec::new();
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::UInt64;
        let base = typed_variable(format, 1018411);
        let by = typed_variable(format, 1018412);
        let mut rounded = base.clone();
        for _ in 0..size {
            let remainder = KernelTerm::machine_binary_shared(
                format,
                MachineBinaryOp::Remainder,
                [rounded.clone(), by.clone()],
            );
            rounded = KernelTerm::machine_binary_shared(
                format,
                MachineBinaryOp::Subtract,
                [rounded, remainder],
            );
        }
        let facts = graph(&[(
            roots::conditions::uint64_less_than(roots::uint64_literal(0), by),
            true,
        )]);
        let condition = crate::kernel::machine_integer::comparison::condition_for_operand_views(
            format,
            CompareRelation::LessEqual,
            [V::Shared(&rounded), V::Shared(&base)],
        );
        let exports = KernelTermExport::machine_export_count();
        let (answer, work) =
            crate::instrumentation::measure_deterministic_work(|| facts.decide_stored(&condition));
        assert_eq!(answer, Some(true));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push(work);
    }
    assert!(
        samples.windows(2).all(|pair| pair[1] <= pair[0] * 5),
        "{samples:?}"
    );
}

#[test]
fn retained_conditional_sum_bounds_preserve_written_intervals() {
    use crate::kernel::KernelTermExport;
    use crate::kernel::machine_integer::comparison::retained_arithmetic_comparison;
    let mut costs = Vec::new();
    for size in [16, 32, 64] {
        let guard = roots::conditions::uint64_less_than(
            typed_variable(MachineIntegerType::UInt64, 1_019_001),
            roots::uint64_literal(10),
        );
        let choice = roots::machine_if(&guard, roots::uint64_literal(0), roots::uint64_literal(1));
        let mut sum = roots::uint64_literal(0);
        for _ in 0..size {
            sum = roots::uint64_binary(MachineBinaryOp::Add, sum, choice.clone());
        }
        let bound =
            |limit| roots::conditions::uint64_less_equal(sum.clone(), roots::uint64_literal(limit));
        let written = bound(size);
        let retained = retained_arithmetic_comparison(written.producer_view()).unwrap();
        let too_tight = retained_arithmetic_comparison(bound(size - 1).producer_view()).unwrap();
        let zero = retained_arithmetic_comparison(bound(0).producer_view()).unwrap();
        let parent = DifferenceGraph::new();
        assert_eq!(parent.decide_stored(&written), Some(true));
        let exports = KernelTermExport::machine_export_count();
        let (answer, cost) =
            crate::instrumentation::measure_deterministic_work(|| parent.decide_stored(&retained));
        assert_eq!(answer, Some(true));
        assert_eq!(parent.decide_stored(&too_tight), None);
        assert_eq!(parent.decide_stored(&zero), None);
        let mut child = parent.clone();
        child.assume_stored_condition(&guard, true);
        assert_eq!(child.decide_stored(&zero), Some(true));
        assert_eq!(parent.decide_stored(&zero), None);
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        costs.push(cost);
    }
    assert!(costs[0] > 0);
    assert!(
        costs.windows(2).all(|pair| pair[1] <= pair[0] * 3 + 32),
        "{costs:?}"
    );
}
