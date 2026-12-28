// Scaling tests of `src/kernel/equality_graph/narrow_tests.rs`: deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;
use crate::kernel::{CompareRelation, MachineOperandView, StoredConditionTerm};

const DEPTHS: [u64; 4] = [8, 32, 128, 512];

/// The work added per element, which must be about the same at every size
/// step.
fn assert_constant_step(name: &str, samples: &[usize]) {
    assert!(
        samples[0] > 0 && samples[3] > samples[0],
        "{name}: {samples:?}"
    );
    let step = |i: usize| (samples[i + 1] - samples[i]) as f64 / (DEPTHS[i + 1] - DEPTHS[i]) as f64;
    // Within a tenth of the first step: union-find bookkeeping varies a
    // little with the classes' sizes.
    for i in 1..DEPTHS.len() - 1 {
        assert!(
            (step(i) - step(0)).abs() <= step(0) / 10.0,
            "{name}: {samples:?}"
        );
    }
}

/// A late literal visits only the applications that use it. Alternate
/// operand order to cover the left edge of the curried binary operator.
#[test]
fn narrow_arithmetic_follows_only_its_constant_uses() {
    let _session = crate::kernel::VerificationSession::enter();
    let format = Ty::UInt16;
    let width = W::Bits16;
    let cost = |depth, unrelated| {
        let graph = EqualityGraph::default();
        let mut state = graph.state.lock().expect("equality graph");
        let terms = &mut state.terms;
        for i in 0..unrelated {
            let word = var(format, 10_000 + i);
            let other = binary(format, Op::Multiply, word, constant(format, 3));
            add_typed_equality(terms, width, &other, &var(format, 20_000 + i));
        }
        let input = var(format, 1);
        let mut value = input.clone();
        for index in 0..depth {
            let mut one = constant(format, 1);
            if index % 2 == 0 {
                std::mem::swap(&mut one, &mut value);
            }
            value = binary(format, Op::Add, one, value);
        }
        let zero = constant(format, 0);
        assert!(!are_typed_equal(terms, width, &value, &zero));
        let seed = constant(format, 65536 - u128::from(depth));
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            add_typed_equality(terms, width, &input, &seed);
            assert!(are_typed_equal(terms, width, &value, &zero));
        });
        work
    };
    let fixed = DEPTHS.map(|size| cost(8, size));
    assert!(fixed.iter().all(|n| *n == fixed[0]), "{fixed:?}");
    let growing = DEPTHS.map(|size| cost(size, 0));
    assert_constant_step("narrow operations", &growing);
}

/// A 32-bit equation whose side is an 8- or 16-bit value is interned at
/// the side's width, read from the sides' roots (`root_width`): the width
/// reads per interned equation stay the same however deep its sides are,
/// and its decision's work does not grow with the sides' size. A recursive width
/// check (`term_width`) would read every node of both sides.
#[test]
fn narrow_equation_width_reads_are_root_bounded() {
    let _session = crate::kernel::VerificationSession::enter();
    for (format, width) in [(Ty::UInt8, W::Bits8), (Ty::Int16, W::Bits16)] {
        let mut reads = Vec::new();
        let mut samples = Vec::new();
        for depth in DEPTHS {
            let mut side = var(format, 20_000);
            for index in 1..depth {
                side = binary(format, Op::Add, side, var(format, 20_000 + index));
            }
            let graph = EqualityGraph::default();
            let mut state = graph.state.lock().expect("equality graph");
            add_typed_equality(&mut state.terms, width, &side, &var(format, 90_000 + depth));
            crate::kernel::WIDTH_NODE_READS.with(|reads| reads.set(0));
            let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
                // Decided by the condition's truth, then by the sides'
                // classes (`narrow_equation`).
                let mut knows = |right| {
                    let key = state.terms.register_machine_comparison_operands(
                        Ty::Int32,
                        CompareRelation::Equal,
                        [&side, &var(format, right)].map(MachineOperandView::Shared),
                    );
                    state.terms.lookup_comparison(key, true)
                };
                assert!(knows(90_000 + depth));
                assert!(!knows(91_000 + depth));
            });
            reads.push(crate::kernel::WIDTH_NODE_READS.with(|reads| reads.get()));
            samples.push(work);
        }
        assert!(
            reads.iter().all(|&count| count == reads[0] && count <= 6),
            "{format:?}: width reads {reads:?}"
        );
        // Over shared roots the decision reads the sides' classes, not
        // their nodes: its work does not grow with their depth.
        assert!(
            samples.iter().all(|work| *work == samples[0]),
            "{format:?} equation: {samples:?}"
        );
    }
}

/// A chain of `n` casts between narrow formats over a 32-bit operand folds
/// to its constant when the operand learns one late: each cast's operand is
/// a variable equated with the previous cast (so the cast constructor cannot
/// compose them), each cast folds once from its operand class's constant,
/// and the learning costs work linear in `n`. The chain's last cast is the
/// constant its bits give.
#[test]
fn narrow_cast_chains_fold_a_late_constant_in_linear_work() {
    let _session = crate::kernel::VerificationSession::enter();
    // A cycle of sign casts, a narrowing and a widening through every
    // narrow format.
    let formats = [Ty::UInt8, Ty::Int8, Ty::Int16, Ty::UInt16];
    let mut samples = Vec::new();
    for depth in DEPTHS {
        let graph = EqualityGraph::default();
        let mut state = graph.state.lock().expect("equality graph");
        let operand = var(Ty::Int32, 30_000);
        let mut chain = cast(Ty::UInt32, formats[0], operand.clone());
        let mut bits: u128 = 0x1f0 & 0xff;
        let mut last = formats[0];
        for index in 1..depth {
            let next = formats[index as usize % formats.len()];
            let link = var(last, 40_000 + index);
            add_typed_equality(&mut state.terms, W::of_machine_type(last), &link, &chain);
            chain = cast(last, next, link);
            // The cast's bits: the source's value at the destination's width.
            let source_bits = last.bits();
            let value = if last.is_signed() && bits >> (source_bits - 1) & 1 == 1 {
                bits | !((1u128 << source_bits) - 1)
            } else {
                bits
            };
            bits = value & ((1u128 << next.bits()) - 1);
            last = next;
        }
        let width = W::of_machine_type(last);
        let expected = constant(last, bits);
        assert!(!are_typed_equal(&mut state.terms, width, &chain, &expected));
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            add_typed_equality(
                &mut state.terms,
                W::Bits32,
                &operand,
                &crate::kernel::test_terms::int32_literal(0x1f0),
            );
            assert!(
                are_typed_equal(&mut state.terms, width, &chain, &expected),
                "depth {depth}: {last:?} {bits:#x}"
            );
        });
        samples.push(work);
    }
    assert_constant_step("narrow cast chain", &samples);
}

#[test]
fn narrow_store_equation_queries_do_not_walk_alias_classes_or_unrelated_cells() {
    narrow_store_equation_query_scaling([1, 4, 8, 16]);
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 9s parallel, large narrow-store query histories across all formats and alias patterns"]
fn narrow_store_equation_queries_with_large_histories() {
    narrow_store_equation_query_scaling([16, 64, 256, 1024]);
}

fn narrow_store_equation_query_scaling(sizes: [u64; 4]) {
    for format in [Ty::Int8, Ty::UInt8, Ty::Int16, Ty::UInt16] {
        for related in [false, true] {
            let mut samples = Vec::new();
            for size in sizes {
                let _session = crate::kernel::VerificationSession::enter();
                let cell = |i| Address::new("narrow".into(), AddressOffset::constant(i * 4));
                let stored = narrow_stored_value(format, 7);
                let mut memory = SymbolicMemory::new().with_block("narrow", (size as u32 + 1) * 4);
                let mut facts = PureFactContext::new();
                for i in 1..=size {
                    memory = memory.store(cell(i as i64), narrow_stored_value(format, 3));
                    facts = facts.assume_condition_field(
                        StoredConditionTerm::address_equal(
                            &Address::symbolic(Variable(995000 + i)),
                            &(if related { cell(0) } else { cell(i as i64) }),
                        ),
                        true,
                    );
                }
                memory = memory.store(cell(0), stored.clone());
                let query = Address::symbolic(Variable(999999));
                facts = facts.assume_condition_field(
                    StoredConditionTerm::address_equal(&query.clone(), &cell(0)),
                    true,
                );
                facts = facts.assume_proposition(
                    crate::kernel::memory_history::store_value_equation(&memory, &cell(0), &stored)
                        .unwrap(),
                );
                let memory = intern_memory(memory);
                let kind = LoadKind::of_value(&stored).unwrap();
                let read = crate::kernel::eval::select_exact_scalar_cell(
                    &ProgramPoint::unplaced(&memory),
                    &query,
                    kind,
                    kind.byte_width(),
                )
                .selected_scalar_operand(format, kind);
                let (ok, work) = crate::instrumentation::measure_deterministic_work(|| {
                    narrow_equal(&facts.equality_graph, format, &read, &constant(format, 7))
                });
                assert!(ok, "{format:?}, related={related}, size={size}");
                samples.push(work);
            }
            assert!(
                samples.windows(2).all(|p| p[0] == p[1]),
                "{format:?}, related={related}: {samples:?}"
            );
        }
    }
}
