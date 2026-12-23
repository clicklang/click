// Scaling tests of `src/kernel/equality_graph/machine_relations_tests.rs`: deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

const SIZES: [u64; 4] = [16, 64, 256, 1024];

/// Work at each of [`SIZES`] grows at most linearly: from one size to the
/// next, by no more than `slope` units per added element.
fn assert_linear(name: &str, work: &[usize], slope: usize) {
    for (pair, sizes) in work.windows(2).zip(SIZES.windows(2)) {
        let added = (sizes[1] - sizes[0]) as usize;
        assert!(
            pair[1] <= pair[0] + slope * added,
            "{name}: {} -> {} elements cost {} -> {}",
            sizes[0],
            sizes[1],
            pair[0],
            pair[1]
        );
    }
}

/// A chain of `size` 64-bit signed operations under its unsigned reading,
/// and the unsigned chain over the operands' readings.
fn reinterpreted_chain(size: u64) -> (KernelTerm, KernelTerm) {
    use crate::kernel::MachineBinaryOp as Op;
    let ops = [Op::Add, Op::Multiply, Op::BitwiseXor, Op::Subtract];
    let mut signed = var(Ty::Int64, 182_000);
    let mut unsigned = legacy(E::UInt64FromInt64, &var(Ty::Int64, 182_000));
    for index in 0..size {
        let op = ops[index as usize % ops.len()];
        let operand = var(Ty::Int64, 182_001 + index);
        signed = binary(Ty::Int64, op, &signed, &operand);
        unsigned = binary(
            Ty::UInt64,
            op,
            &unsigned,
            &legacy(E::UInt64FromInt64, &operand),
        );
    }
    (legacy(E::UInt64FromInt64, &signed), unsigned)
}

/// σ over a chain of `n` operations distributes in work linear in `n`:
/// each conversion meets one operator once, and each operand's conversion
/// is interned once.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn sign_cast_distribution_is_linear_in_the_operation_chain() {
    let mut work = Vec::new();
    for size in SIZES {
        let _session = VerificationSession::enter();
        let (reinterpreted, unsigned) = reinterpreted_chain(size);
        let (equal, units) = crate::instrumentation::measure_deterministic_work(|| {
            EqualityGraph::default().are_uint64_equal(&reinterpreted, &unsigned)
        });
        assert!(equal, "size {size}");
        work.push(units);
    }
    assert_linear("σ distribution", &work, 60);
}

/// `n` low words interned before `n` facts `y == a + b` make them sums:
/// each union fires its class's conversions once, so the facts and the
/// queries cost linear work, not one pass over every conversion per fact.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.7s in the parallel gate"]
fn class_triggered_distribution_scales_with_merges() {
    let mut work = Vec::new();
    let mut construction_work = Vec::new();
    for size in SIZES {
        let _session = VerificationSession::enter();
        // The graph receives these terms as inputs. Keep their construction
        // outside the graph-work measurement, and bound it separately.
        let (inputs, built) = crate::instrumentation::measure_deterministic_work(|| {
            (0..size)
                .map(|index| {
                    let value = |slot: u64| var(Ty::UInt64, 183_000 + 3 * index + slot);
                    let left = value(0);
                    let right = value(1);
                    let third = value(2);
                    let low_word = low(&left);
                    let wide_sum = binary(
                        Ty::UInt64,
                        crate::kernel::MachineBinaryOp::Add,
                        &right,
                        &third,
                    );
                    let low_sum = folded_add(low(&right), low(&third));
                    (left, right, low_word, wide_sum, low_sum)
                })
                .collect::<Vec<_>>()
        });
        let ((), units) = crate::instrumentation::measure_deterministic_work(|| {
            let mut graph = EqualityGraph::default();
            for (_, right, low, _, _) in &inputs {
                assert!(!graph.are_int32_equal(low, right));
            }
            for (left, _, _, wide_sum, _) in &inputs {
                graph.add_uint64_equality(left, wide_sum);
            }
            for (index, (_, _, low, _, low_sum)) in inputs.iter().enumerate() {
                assert!(graph.are_int32_equal(low, low_sum), "size {size}, {index}");
            }
        });
        work.push(units);
        construction_work.push(built);
    }
    assert_linear("merge-triggered distribution", &work, 80);
    assert_linear("merge-triggered input construction", &construction_work, 16);
}

/// A truncation into 8 bits of a chain of `n` 32-bit operations meets the
/// truncation of the same chain over an operand with the same low byte in
/// work linear in `n`.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.9s in the parallel gate"]
fn truncation_of_promoted_arithmetic_is_linear() {
    use crate::kernel::MachineBinaryOp as Op;
    let ops = [
        Op::Add,
        Op::Multiply,
        Op::BitwiseXor,
        Op::Subtract,
        Op::BitwiseAnd,
    ];
    let mut work = Vec::new();
    for size in SIZES {
        let _session = VerificationSession::enter();
        let chain = |base: KernelTerm| {
            let mut term = base;
            for index in 0..size {
                let op = ops[index as usize % ops.len()];
                term = binary(Ty::Int32, op, &term, &var(Ty::Int32, 184_010 + index));
            }
            cast(Ty::UInt32, Ty::UInt8, term)
        };
        let (a, c) = (var(Ty::Int32, 184_000), var(Ty::Int32, 184_001));
        let (left, right) = (chain(a.clone()), chain(c.clone()));
        let ((), units) = crate::instrumentation::measure_deterministic_work(|| {
            let mut graph = EqualityGraph::default();
            graph.add_int32_equality(
                &cast(Ty::UInt32, Ty::UInt8, a.clone()),
                &cast(Ty::UInt32, Ty::UInt8, c.clone()),
            );
            assert!(graph.are_int32_equal(&left, &right), "size {size}");
        });
        work.push(units);
    }
    // About 211 units per element at every size step (measured
    // 2026-10-31). Each level of each chain interns, beside its 32-bit
    // operator, a native 8-bit cast of its own width, the R-dist 8-bit
    // operator over the casts of its operands, and for each new cast its
    // `int32` and `uint32` widenings joined with its rule-K7' masked word.
    // Under the former 32-bit carrier the cast was one node joined with its
    // word, so the slope was below 150. The added work is those nodes'
    // interning, unions and reindexing, constant per node.
    assert_linear("narrow truncation", &work, 230);
}

#[test]
fn wide_cast_composition_scales_with_selected_chain_not_unrelated_classes() {
    for unrelated in [0, 128, 512] {
        for size in [16, 64, 256] {
            let _session = VerificationSession::enter();
            let mut graph = EqualityGraph::default();
            for i in 0..unrelated {
                graph.add_int32_equality(
                    &var(Ty::Int32, 195_000 + 2 * i),
                    &var(Ty::Int32, 195_001 + 2 * i),
                );
            }
            let original = var(Ty::Int64, 196_100);
            let mut term = cast(Ty::Int64, Ty::UInt128, original.clone());
            let mut format = Ty::UInt128;
            for _ in 0..size {
                let destination = if format == Ty::UInt128 {
                    Ty::Int128
                } else {
                    Ty::UInt128
                };
                term = cast(format, destination, term);
                format = destination;
            }
            let restored = cast(format, Ty::Int64, term);
            let (equal, work) = crate::instrumentation::measure_deterministic_work(|| {
                graph.are_uint64_equal(&restored, &original)
            });
            assert!(equal);
            assert!(
                work <= 128 * (size + 1),
                "size={size}, unrelated={unrelated}, work={work}"
            );
        }
    }
}

/// A chain of `size` native `uint8` operations, and C's spelling of the same
/// chain: each step promoted to `int32` and narrowed back.
fn narrow_chain(size: u64) -> (KernelTerm, KernelTerm) {
    use crate::kernel::MachineBinaryOp as Op;
    // Not `^`: the 32-bit constructor flattens and orders an exclusive-or
    // chain, so C's spelling of a chain is not the narrow chain's shape.
    let ops = [Op::Add, Op::Multiply, Op::Subtract];
    let mut native = var(Ty::UInt8, 184_000);
    let mut promoted = var(Ty::UInt8, 184_000);
    for index in 0..size {
        let op = ops[index as usize % ops.len()];
        let operand = var(Ty::UInt8, 184_001 + index);
        native = binary(Ty::UInt8, op, &native, &operand);
        promoted = cast(
            Ty::Int32,
            Ty::UInt8,
            binary(
                Ty::Int32,
                op,
                &cast(Ty::UInt8, Ty::Int32, promoted),
                &cast(Ty::UInt8, Ty::Int32, operand),
            ),
        );
    }
    (native, promoted)
}

/// Rule N fires once per native operator, and R-dist with R-comp once per
/// narrowing, so relating a chain of `n` native operators to its promoted
/// spelling costs work linear in `n`.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 2.6s in the parallel gate"]
fn native_narrow_promotion_is_linear_in_the_operation_chain() {
    let mut work = Vec::new();
    for size in SIZES {
        let _session = VerificationSession::enter();
        let (native, promoted) = narrow_chain(size);
        let (equal, units) = crate::instrumentation::measure_deterministic_work(|| {
            let graph = EqualityGraph::default();
            let mut state = graph.state.lock().expect("equality graph");
            are_typed_equal(
                &mut state.terms,
                crate::kernel::CarrierWidth::Bits8,
                &native,
                &promoted,
            )
        });
        assert!(equal, "size {size}");
        work.push(units);
    }
    assert_linear("rule N", &work, 600);
}

/// Rule N fires where a native operator is widened: the widening of each of
/// `n` native `uint8` operators meets the masked 32-bit operator of its
/// operands' widenings (rule K7'). Each firing is constant work, so `n`
/// widened operators cost work linear in `n`.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.1s in the parallel gate"]
fn widened_native_narrow_operators_are_linear() {
    use crate::kernel::MachineBinaryOp as Op;
    let ops = [Op::Add, Op::Multiply, Op::Subtract, Op::ShiftLeft];
    let mut work = Vec::new();
    for size in SIZES {
        let _session = VerificationSession::enter();
        let widen = |term: KernelTerm| cast(Ty::UInt8, Ty::Int32, term);
        let ((), units) = crate::instrumentation::measure_deterministic_work(|| {
            let graph = EqualityGraph::default();
            for index in 0..size {
                let op = ops[index as usize % ops.len()];
                let (a, b) = (
                    var(Ty::UInt8, 185_000 + 2 * index),
                    var(
                        if op == Op::ShiftLeft {
                            Ty::Int32
                        } else {
                            Ty::UInt8
                        },
                        185_001 + 2 * index,
                    ),
                );
                let native = binary(Ty::UInt8, op, &a, &b);
                let right = if op == Op::ShiftLeft { b } else { widen(b) };
                let masked = binary(
                    Ty::Int32,
                    Op::BitwiseAnd,
                    &binary(Ty::Int32, op, &widen(a), &right),
                    &int32_literal(255),
                );
                assert!(
                    graph.are_int32_equal(&widen(native), &masked),
                    "size {size} {op:?}"
                );
            }
        });
        work.push(units);
    }
    assert_linear("widened rule N", &work, 1000);
}

/// A chain of `size` 32-bit operations over `int32` operands and the same
/// chain at `uint32` over the operands' σ: σ of the first is the second.
fn sign_cast32_chain(size: u64) -> (KernelTerm, KernelTerm) {
    use crate::kernel::MachineBinaryOp as Op;
    let ops = [Op::Add, Op::Multiply, Op::BitwiseAnd, Op::Subtract];
    let sigma = |value| cast(Ty::Int32, Ty::UInt32, value);
    let mut signed = var(Ty::Int32, 186_000);
    let mut unsigned = sigma(var(Ty::Int32, 186_000));
    for index in 0..size {
        let op = ops[index as usize % ops.len()];
        let operand = var(Ty::Int32, 186_001 + index);
        signed = binary(Ty::Int32, op, &signed, &operand);
        unsigned = binary(Ty::UInt32, op, &unsigned, &sigma(operand));
    }
    (sigma(signed), unsigned)
}

/// σ over a chain of `n` 32-bit operations meets the `uint32` chain over
/// its operands' σ in work linear in `n`, at a bounded constant per
/// operation: each σ meets one operator once (R-dist), and each σ the rule
/// interns is inverted once (R0) and composed once with the σ it inverts
/// (R-comp). Measured 2026-11-02: about 174 units per operation at every
/// size step, against about 53 for the 64-bit reinterpretation
/// (`sign_cast_distribution_is_linear_in_the_operation_chain`), whose
/// inverse is the word itself and interns no node. The bound below is
/// per operation, so a constant blowup fails it at every size.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 1.6s in the parallel gate"]
fn sign_cast32_distribution_is_linear_in_the_operation_chain() {
    let mut work = Vec::new();
    for size in SIZES {
        let _session = VerificationSession::enter();
        let (cast_chain, unsigned) = sign_cast32_chain(size);
        let (equal, units) = crate::instrumentation::measure_deterministic_work(|| {
            EqualityGraph::default().are_int32_equal(&cast_chain, &unsigned)
        });
        assert!(equal, "size {size}");
        assert!(
            units <= 200 * (size as usize + 1),
            "size {size}: {units} units"
        );
        work.push(units);
    }
    assert_linear("σ distribution at 32 bits", &work, 200);
}

/// R0 at 32 bits: `n` facts `u_i == σ(x_i)` answer `σ(u_i) == x_i` with one
/// inversion each, so the facts and queries cost work linear in `n`, at a
/// constant per pair bounded by a few times the cost of the facts alone.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn sign_cast32_inverse_is_constant_work_per_cast() {
    let sigma = |source: Ty, destination: Ty, value| cast(source, destination, value);
    let mut work = Vec::new();
    for size in SIZES {
        let _session = VerificationSession::enter();
        let pair = |index: u64| {
            (
                var(Ty::Int32, 187_000 + 2 * index),
                var(Ty::Int32, 187_001 + 2 * index),
            )
        };
        // The same facts and queries with no σ: `u_i == x_i`.
        let ((), plain) = crate::instrumentation::measure_deterministic_work(|| {
            let mut graph = EqualityGraph::default();
            for index in 0..size {
                let (u, x) = pair(index);
                graph.add_int32_equality(&u, &x);
                assert!(graph.are_int32_equal(&x, &u));
            }
        });
        let ((), units) = crate::instrumentation::measure_deterministic_work(|| {
            let mut graph = EqualityGraph::default();
            for index in 0..size {
                let (u, x) = pair(index);
                graph.add_int32_equality(&u, &sigma(Ty::Int32, Ty::UInt32, x.clone()));
                assert!(
                    graph.are_int32_equal(&sigma(Ty::UInt32, Ty::Int32, u), &x),
                    "size {size}, {index}"
                );
            }
        });
        assert!(
            units <= 8 * plain + 64,
            "size {size}: {units} units against {plain} for plain facts"
        );
        work.push(units);
    }
    assert_linear("σ inverse", &work, 120);
}

/// A chain of `n` 32-bit operations costs the same at `uint32` as at
/// `int32`: an operator of either format is one e-graph operator, so
/// deciding the chain over equal operands is the same work, linear in `n`.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.5s in the parallel gate"]
fn uint32_and_int32_chains_cost_alike() {
    use crate::kernel::MachineBinaryOp as Op;
    let ops = [
        Op::Add,
        Op::Multiply,
        Op::BitwiseXor,
        Op::Subtract,
        Op::BitwiseOr,
    ];
    let mut work = Vec::new();
    for size in SIZES {
        let mut units_at = Vec::new();
        for format in [Ty::Int32, Ty::UInt32] {
            let _session = VerificationSession::enter();
            let chain = |base: KernelTerm| {
                let mut term = base;
                for index in 0..size {
                    let op = ops[index as usize % ops.len()];
                    term = binary(format, op, &term, &var(format, 188_010 + index));
                }
                term
            };
            let (a, b) = (var(format, 188_000), var(format, 188_001));
            let (left, right) = (chain(a.clone()), chain(b.clone()));
            let ((), units) = crate::instrumentation::measure_deterministic_work(|| {
                let mut graph = EqualityGraph::default();
                graph.add_machine_equality(format, [V::Shared(&a), V::Shared(&b)]);
                assert!(
                    graph.are_int32_equal(&left, &right),
                    "{format:?} size {size}"
                );
            });
            units_at.push(units);
        }
        assert_eq!(
            units_at[0], units_at[1],
            "size {size}: int32 and uint32 chains"
        );
        work.push(units_at[1]);
    }
    assert_linear("uint32 chain", &work, 60);
}

/// Folding a widening of a constant class costs constant work per firing:
/// the query's work grows with the equality chain that carries the
/// constant to the widened class, linearly, and not with unrelated classes.
#[test]
fn a_widening_of_a_constant_class_folds_with_constant_work() {
    let mut first_size = Vec::new();
    for unrelated in [0, 128, 512] {
        let mut work = Vec::new();
        for size in SIZES {
            let _session = VerificationSession::enter();
            let mut graph = EqualityGraph::default();
            for i in 0..unrelated {
                graph.add_int32_equality(
                    &var(Ty::Int32, 198_000 + 2 * i),
                    &var(Ty::Int32, 198_001 + 2 * i),
                );
            }
            let first = var(Ty::Int32, 199_000);
            let widened = cast(Ty::Int32, Ty::UInt64, first.clone());
            assert!(!graph.are_uint64_equal(&widened, &uint64_literal(u64::MAX)));
            let (equal, units) = crate::instrumentation::measure_deterministic_work(|| {
                let mut previous = first.clone();
                for index in 1..=size {
                    let next = var(Ty::Int32, 199_000 + index);
                    graph.add_int32_equality(&previous, &next);
                    previous = next;
                }
                graph.add_int32_equality(&previous, &int32_literal(u32::MAX));
                graph.are_uint64_equal(&widened, &uint64_literal(u64::MAX))
            });
            assert!(equal, "size {size}, unrelated {unrelated}");
            work.push(units);
        }
        assert_linear(&format!("widening fold, {unrelated} unrelated"), &work, 200);
        first_size.push(work[0]);
    }
    // Unrelated classes add no work to the fold.
    assert!(
        first_size.iter().all(|units| *units <= first_size[0] + 64),
        "unrelated classes changed the fold's work: {first_size:?}"
    );
}

/// Facts whose class holds an operation on its own unsigned reading, `x ==
/// int64(uint64(x) - q)`, each cost the same bounded work: a closure that
/// passes `FIRINGS_IN_QUEUE_ORDER` relations delays the ones that would
/// convert the new conversions again. Without the delay the first never ends.
#[test]
fn cyclic_conversions_scale_with_the_facts_that_hold_them() {
    use crate::kernel::MachineBinaryOp as Op;
    let samples = [2_u64, 4, 8, 16].map(|size| {
        let _session = VerificationSession::enter();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            let mut graph = EqualityGraph::default();
            for index in 0..size {
                let id = 197_400 + 2 * index;
                let (x, q) = (var(Ty::Int64, id), var(Ty::UInt64, id + 1));
                let reading = legacy(E::UInt64FromInt64, &x);
                graph.add_uint64_equality(&x, &binary(Ty::UInt64, Op::Subtract, &reading, &q));
            }
        });
        work
    });
    assert!(
        samples.windows(2).all(|pair| pair[1] <= pair[0] * 5 / 2),
        "{samples:?}"
    );
}
