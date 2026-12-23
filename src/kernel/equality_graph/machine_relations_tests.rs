//! The cross-format relations R0, R-dist and R-comp in the e-graph
//! (`terms/machine_relations.rs`; `design/machine-integers.md`, Decisions,
//! 2026-10-29), at the conversions the term arena spells as nodes: σ, the
//! 64-bit reinterpretation, the low word, the extensions and the
//! conversions into 8 and 16 bits.

use super::*;
use crate::kernel::MachineIntegerType as Ty;
use crate::kernel::MachineOperandView as V;
use crate::kernel::VerificationSession;
use crate::kernel::test_terms::{
    folded_add, int32_literal, int32_var, machine_literal, machine_variable, uint32_literal,
    uint64_literal,
};
use crate::kernel::{KernelTermNode, MachineBinaryOp, MachineCastSpelling as E};

/// The variable `id` at `format`.
fn var(format: Ty, id: u64) -> KernelTerm {
    machine_variable(format, Variable(id))
}

/// The integral conversion `machine_integer_cast` builds.
fn cast(source: Ty, destination: Ty, value: KernelTerm) -> KernelTerm {
    value
        .with_machine_observation_type(source)
        .checking_machine_cast(source, destination)
}

/// `left op right` at `format`, folded as `machine_binary` folds it.
fn binary(format: Ty, op: MachineBinaryOp, left: &KernelTerm, right: &KernelTerm) -> KernelTerm {
    KernelTerm::machine_binary_folded(format, op, [V::Shared(left), V::Shared(right)])
}

/// The legacy conversion of `spelling`, folded as its old constructor folds it.
fn legacy(spelling: E, value: &KernelTerm) -> KernelTerm {
    let (source, destination) = spelling.legacy_formats().expect("a legacy spelling");
    KernelTerm::machine_cast_folded(spelling, source, destination, V::Shared(value))
}

/// The low word of a 64-bit value (`uint32_from_64`).
fn low(value: &KernelTerm) -> KernelTerm {
    legacy(E::UInt32From64, value)
}

/// Admits `left == right` between two native values of `width`.
fn add_typed_equality(
    terms: &mut terms::TermClasses,
    width: crate::kernel::CarrierWidth,
    left: &KernelTerm,
    right: &KernelTerm,
) -> bool {
    terms.add_machine_equality(width, [V::Shared(left), V::Shared(right)])
}

/// Whether two native values of `width` share a class.
fn are_typed_equal(
    terms: &mut terms::TermClasses,
    width: crate::kernel::CarrierWidth,
    left: &KernelTerm,
    right: &KernelTerm,
) -> bool {
    let [left, right] = terms.machine_classes(width, [V::Shared(left), V::Shared(right)]);
    terms.class_root(left) == terms.class_root(right)
}

/// R-dist at the low word: the low word of a 64-bit sum, difference,
/// product or bitwise operation is the 32-bit operation of the low words,
/// whatever the operands' signedness.
#[test]
fn the_low_word_distributes_over_the_sign_free_64_bit_operators() {
    let _session = VerificationSession::enter();
    use crate::kernel::MachineBinaryOp as Op;
    for format in [Ty::Int64, Ty::UInt64] {
        for op in [
            Op::Add,
            Op::Subtract,
            Op::Multiply,
            Op::BitwiseAnd,
            Op::BitwiseOr,
            Op::BitwiseXor,
        ] {
            let (a, b) = (var(format, 181_001), var(format, 181_002));
            let wide = binary(format, op, &a, &b);
            let low_word = low(&wide);
            let narrow = binary(Ty::Int32, op, &low(&a), &low(&b));
            let graph = EqualityGraph::default();
            assert!(
                graph.are_int32_equal(&low_word, &narrow),
                "{format:?} {op:?}"
            );
        }
    }
}

/// R-dist does not hold for division, remainder or the right shift, whose
/// results' low bits depend on the high bits; the rule leaves them alone.
#[test]
fn the_low_word_does_not_distribute_over_division_or_the_right_shift() {
    let _session = VerificationSession::enter();
    use crate::kernel::MachineBinaryOp as Op;
    for op in [Op::Divide, Op::Remainder, Op::ShiftRight] {
        let (a, b) = (var(Ty::UInt64, 181_011), var(Ty::UInt64, 181_012));
        let low_word = low(&binary(Ty::UInt64, op, &a, &b));
        let narrow = binary(Ty::UInt32, op, &low(&a), &low(&b));
        let graph = EqualityGraph::default();
        assert!(!graph.are_int32_equal(&low_word, &narrow), "{op:?}");
    }
}

/// R-dist at the same width: the 64-bit unsigned reading of a signed sum
/// is the unsigned sum of the readings (σ distributes).
#[test]
fn the_64_bit_reinterpretation_distributes_over_a_sum() {
    let _session = VerificationSession::enter();
    use crate::kernel::MachineBinaryOp as Op;
    let (a, b) = (var(Ty::Int64, 181_021), var(Ty::Int64, 181_022));
    let reinterpreted = legacy(E::UInt64FromInt64, &binary(Ty::Int64, Op::Add, &a, &b));
    let unsigned = binary(
        Ty::UInt64,
        Op::Add,
        &legacy(E::UInt64FromInt64, &a),
        &legacy(E::UInt64FromInt64, &b),
    );
    let graph = EqualityGraph::default();
    assert!(graph.are_uint64_equal(&reinterpreted, &unsigned));
}

/// R-dist fires when a union brings the operator to the conversion: the
/// low word of `y` meets the sum of low words once `y == a + b` is known,
/// in either order of interning.
#[test]
fn the_low_word_of_a_value_learned_equal_to_a_sum_distributes() {
    let _session = VerificationSession::enter();
    use crate::kernel::MachineBinaryOp as Op;
    for intern_first in [false, true] {
        let (a, b, y) = (
            var(Ty::UInt64, 181_031),
            var(Ty::UInt64, 181_032),
            var(Ty::UInt64, 181_033),
        );
        let sum = binary(Ty::UInt64, Op::Add, &a, &b);
        let low_y = low(&y);
        let low_sum = folded_add(low(&a), low(&b));
        let mut graph = EqualityGraph::default();
        if intern_first {
            assert!(!graph.are_int32_equal(&low_y, &low_sum));
        }
        graph.add_uint64_equality(&y, &sum);
        assert!(graph.are_int32_equal(&low_y, &low_sum), "{intern_first}");
    }
}

/// R-dist into 8 bits: truncating a 32-bit sum keeps only its operands'
/// low bytes, so two sums whose left operands truncate alike truncate
/// alike, though the operands differ.
#[test]
fn a_narrow_truncation_of_a_sum_depends_only_on_the_operands_truncations() {
    let _session = VerificationSession::enter();
    for destination in [Ty::UInt8, Ty::Int8, Ty::UInt16, Ty::Int16] {
        let (a, c, b) = (
            int32_var(Variable(181_041)),
            int32_var(Variable(181_042)),
            int32_var(Variable(181_043)),
        );
        let left = cast(Ty::UInt32, destination, folded_add(a.clone(), b.clone()));
        let right = cast(Ty::UInt32, destination, folded_add(c.clone(), b.clone()));
        let mut graph = EqualityGraph::default();
        assert!(!graph.are_int32_equal(&left, &right), "{destination:?}");
        graph.add_int32_equality(
            &cast(Ty::UInt32, destination, a),
            &cast(Ty::UInt32, destination, c),
        );
        assert!(graph.are_int32_equal(&left, &right), "{destination:?}");
    }
}

/// A shift by a constant below the destination's width distributes; a
/// shift by more does not (its truncation is zero, not a narrow shift).
#[test]
fn a_narrow_truncation_distributes_over_a_short_left_shift_only() {
    let _session = VerificationSession::enter();
    for (count, distributes) in [(3u32, true), (9, false)] {
        let (a, c) = (int32_var(Variable(181_051)), int32_var(Variable(181_052)));
        let shifted = |value: KernelTerm| {
            cast(
                Ty::UInt32,
                Ty::UInt8,
                binary(
                    Ty::Int32,
                    MachineBinaryOp::ShiftLeft,
                    &value,
                    &int32_literal(count),
                ),
            )
        };
        let mut graph = EqualityGraph::default();
        graph.add_int32_equality(
            &cast(Ty::UInt32, Ty::UInt8, a.clone()),
            &cast(Ty::UInt32, Ty::UInt8, c.clone()),
        );
        assert_eq!(
            graph.are_int32_equal(&shifted(a), &shifted(c)),
            distributes,
            "count {count}"
        );
    }
}

/// R-comp: the low word of a value known to be a sign or zero extension is
/// the extended value, and a truncation of a value known to be a
/// truncation is one truncation. (The constructors compose a conversion of
/// a conversion they are given; the rule composes through a class.)
#[test]
fn conversions_compose_through_a_class() {
    let _session = VerificationSession::enter();
    let x = int32_var(Variable(181_061));
    for extended in [legacy(E::Int64From32, &x), legacy(E::UInt64From32, &x)] {
        let y = var(Ty::UInt64, 181_062);
        let mut graph = EqualityGraph::default();
        assert!(!graph.are_int32_equal(&low(&y), &x));
        graph.add_uint64_equality(&y, &extended);
        assert!(graph.are_int32_equal(&low(&y), &x));
    }
    // `y` is a 16-bit value, equated at its width; the two byte casts are
    // 8-bit values compared at theirs.
    let y = var(Ty::Int16, 181_063);
    let graph = EqualityGraph::default();
    let mut state = graph.state.lock().expect("equality graph");
    add_typed_equality(
        &mut state.terms,
        crate::kernel::CarrierWidth::Bits16,
        &y,
        &cast(Ty::UInt32, Ty::Int16, x.clone()),
    );
    assert!(are_typed_equal(
        &mut state.terms,
        crate::kernel::CarrierWidth::Bits8,
        &cast(Ty::Int16, Ty::UInt8, y.clone()),
        &cast(Ty::UInt32, Ty::UInt8, x.clone())
    ));
    // A widening of a truncation keeps the truncation's sign, not the
    // operand's: it is not the operand's conversion. `z` is an 8-bit value.
    let z = var(Ty::UInt8, 181_064);
    add_typed_equality(
        &mut state.terms,
        crate::kernel::CarrierWidth::Bits8,
        &z,
        &cast(Ty::UInt32, Ty::UInt8, x.clone()),
    );
    assert!(!are_typed_equal(
        &mut state.terms,
        crate::kernel::CarrierWidth::Bits16,
        &cast(Ty::UInt8, Ty::Int16, z),
        &cast(Ty::UInt32, Ty::Int16, x)
    ));
}

/// R0 does not invert a narrow conversion: a narrow operand's word need not
/// be its format's canonical carrier, and the conversion reads only its low
/// bits, so equal conversions do not make their operands equal
/// (`one_byte_one_name_tests` holds the byte read's own rule to this).
#[test]
fn a_narrow_same_width_conversion_is_not_inverted() {
    let _session = VerificationSession::enter();
    for (source, destination) in [(Ty::Int16, Ty::UInt16), (Ty::UInt8, Ty::Int8)] {
        let (a, b) = (int32_var(Variable(181_071)), int32_var(Variable(181_072)));
        let mut graph = EqualityGraph::default();
        graph.add_int32_equality(
            &cast(source, destination, a.clone()),
            &cast(source, destination, b.clone()),
        );
        assert!(
            !graph.are_int32_equal(&a, &b),
            "{source:?} -> {destination:?}"
        );
    }
}

/// σ, the 32-bit sign cast, is a node of its own ("Every format its own
/// nodes", step 4b): σ(x) is not in `x`'s class, R0 carries an equality
/// across it in both directions, R-dist distributes it over the sign-free
/// operators, and σ of a class that holds a constant is that constant.
#[test]
fn the_32_bit_sign_cast_is_a_node_related_by_r0_and_r_dist() {
    use crate::kernel::MachineBinaryOp as Op;
    let _session = VerificationSession::enter();
    let sigma = |source: Ty, value: KernelTerm| {
        let destination = if source == Ty::Int32 {
            Ty::UInt32
        } else {
            Ty::Int32
        };
        cast(source, destination, value)
    };
    let (x, y, u) = (
        int32_var(Variable(181_081)),
        int32_var(Variable(181_082)),
        int32_var(Variable(181_083)),
    );
    let graph = EqualityGraph::default();
    assert!(!graph.are_int32_equal(&sigma(Ty::Int32, x.clone()), &x));
    // R0: equal σ means equal operands, and `u == σ(x)` is `σ(u) == x`.
    let mut graph = EqualityGraph::default();
    graph.add_int32_equality(&sigma(Ty::Int32, x.clone()), &sigma(Ty::Int32, y.clone()));
    assert!(graph.are_int32_equal(&x, &y));
    let mut graph = EqualityGraph::default();
    graph.add_int32_equality(&u, &sigma(Ty::Int32, x.clone()));
    assert!(graph.are_int32_equal(&sigma(Ty::UInt32, u.clone()), &x));
    // R-dist: σ of an `int32` operation is the `uint32` operation of σ of
    // its operands, and back.
    let graph = EqualityGraph::default();
    for op in [
        Op::Add,
        Op::Subtract,
        Op::Multiply,
        Op::BitwiseAnd,
        Op::BitwiseXor,
    ] {
        let signed = binary(Ty::Int32, op, &x, &y);
        let unsigned = binary(
            Ty::UInt32,
            op,
            &sigma(Ty::Int32, x.clone()),
            &sigma(Ty::Int32, y.clone()),
        );
        assert!(
            graph.are_int32_equal(&sigma(Ty::Int32, signed.clone()), &unsigned),
            "{op:?}"
        );
        assert!(
            graph.are_int32_equal(&signed, &sigma(Ty::UInt32, unsigned)),
            "{op:?}"
        );
    }
    // σ of a class learned to hold a constant is that constant.
    let mut graph = EqualityGraph::default();
    graph.add_int32_equality(&x, &int32_literal(u32::MAX));
    assert!(graph.are_int32_equal(&sigma(Ty::Int32, x.clone()), &uint32_literal(u32::MAX)));
}

/// The carrier width of an 8- or 16-bit format.
fn narrow_width(format: Ty) -> crate::kernel::CarrierWidth {
    crate::kernel::CarrierWidth::native(format)
}

/// Rule N with R-dist and R-comp: a native 8- or 16-bit operator and C's
/// promoted spelling of it, the narrowing of the `int32` operator over the
/// operands' widenings, are one value, at either signedness and from either
/// widening; a native shift by a 32-bit count is the narrowed promoted shift.
#[test]
fn a_native_narrow_operator_meets_its_promoted_spelling() {
    let _session = VerificationSession::enter();
    use crate::kernel::MachineBinaryOp as Op;
    for format in [Ty::Int8, Ty::UInt8, Ty::Int16, Ty::UInt16] {
        for op in [
            Op::Add,
            Op::Subtract,
            Op::Multiply,
            Op::BitwiseAnd,
            Op::BitwiseOr,
            Op::BitwiseXor,
            Op::ShiftLeft,
        ] {
            for word in [Ty::Int32, Ty::UInt32] {
                // The two 32-bit left shifts are distinct nodes; rule N
                // spells the `int32` one, as C's promotion does.
                if op == Op::ShiftLeft && word == Ty::UInt32 {
                    continue;
                }
                let (a, b) = (var(format, 181_081), var(format, 181_082));
                let count = int32_var(Variable(181_083));
                let right = if op == Op::ShiftLeft {
                    count.clone()
                } else {
                    b.clone()
                };
                let native = binary(format, op, &a, &right);
                let promoted_right = if op == Op::ShiftLeft {
                    count
                } else {
                    cast(format, word, b)
                };
                let promoted = cast(
                    word,
                    format,
                    binary(word, op, &cast(format, word, a), &promoted_right),
                );
                for native_first in [true, false] {
                    let graph = EqualityGraph::default();
                    let mut state = graph.state.lock().expect("equality graph");
                    let (first, second) = if native_first {
                        (&native, &promoted)
                    } else {
                        (&promoted, &native)
                    };
                    assert!(
                        are_typed_equal(&mut state.terms, narrow_width(format), first, second),
                        "{format:?} {op:?} {word:?} {native_first}"
                    );
                }
            }
        }
        // The complement too.
        let a = var(format, 181_084);
        let native = KernelTerm::machine_unary_folded(
            format,
            crate::kernel::MachineUnaryOp::BitwiseNot,
            V::Shared(&a),
        );
        let promoted = cast(
            Ty::Int32,
            format,
            KernelTerm::machine_unary_folded(
                Ty::Int32,
                crate::kernel::MachineUnaryOp::BitwiseNot,
                V::Shared(&cast(format, Ty::Int32, a)),
            ),
        );
        let graph = EqualityGraph::default();
        let mut state = graph.state.lock().expect("equality graph");
        assert!(
            are_typed_equal(&mut state.terms, narrow_width(format), &native, &promoted),
            "{format:?} ~"
        );
    }
}

/// Rule N relates a native operator to its promoted spelling, not to a
/// different operator: a native sum is not the narrowed promoted difference.
#[test]
fn a_native_narrow_operator_is_not_another_operators_promotion() {
    let _session = VerificationSession::enter();
    use crate::kernel::MachineBinaryOp as Op;
    let (a, b) = (var(Ty::UInt8, 181_091), var(Ty::UInt8, 181_092));
    let native = binary(Ty::UInt8, Op::Add, &a, &b);
    let promoted = cast(
        Ty::Int32,
        Ty::UInt8,
        binary(
            Ty::Int32,
            Op::Subtract,
            &cast(Ty::UInt8, Ty::Int32, a),
            &cast(Ty::UInt8, Ty::Int32, b),
        ),
    );
    let graph = EqualityGraph::default();
    let mut state = graph.state.lock().expect("equality graph");
    assert!(!are_typed_equal(
        &mut state.terms,
        crate::kernel::CarrierWidth::Bits8,
        &native,
        &promoted
    ));
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/equality_graph/machine_relations_tests.rs");
}

#[test]
fn wide_cast_composition_is_an_equality_without_erasing_the_terms() {
    let _session = VerificationSession::enter();
    for source in [Ty::Int32, Ty::UInt32, Ty::Int64, Ty::UInt64] {
        let original = var(source, 189_001);
        let wide = cast(source, Ty::UInt128, original.clone());
        let signed = cast(Ty::UInt128, Ty::Int128, wide);
        let restored = cast(Ty::Int128, source, signed);
        assert_ne!(restored, original, "the cast structure must survive");
        let graph = EqualityGraph::default();
        let equal = if source.bits() == 32 {
            graph.are_int32_equal(&restored, &original)
        } else {
            graph.are_uint64_equal(&restored, &original)
        };
        assert!(equal, "{source:?}");
    }
    // A narrow intermediate loses bits. Widening afterwards cannot restore
    // equality with an arbitrary original 64-bit value.
    let original = var(Ty::Int64, 189_002);
    let narrow = cast(Ty::Int64, Ty::Int32, original.clone());
    let wide = cast(Ty::Int32, Ty::Int128, narrow);
    let restored = cast(Ty::Int128, Ty::Int64, wide);
    assert!(!EqualityGraph::default().are_uint64_equal(&restored, &original));
}

#[test]
fn explicit_wide_add_sub_nodes_cancel_in_the_comparison_graph() {
    let _session = VerificationSession::enter();
    use crate::kernel::MachineBinaryOp as Op;
    for format in [Ty::Int64, Ty::UInt64] {
        let base = var(format, 989_779);
        let literal = |n: u128| machine_literal(format, n);
        let logical = |op, left: &KernelTerm, right: &KernelTerm| {
            KernelTerm::logical_machine_binary(format, op, [V::Shared(left), V::Shared(right)])
        };
        let sum = logical(Op::Add, &base, &literal(1));
        let difference = |n| logical(Op::Subtract, &sum, &literal(n));
        let graph = EqualityGraph::default();
        for (op, left, right, expected) in [
            (Op::Add, literal(0), base.clone(), base.clone()),
            (Op::Add, base.clone(), literal(0), base.clone()),
            (Op::Subtract, base.clone(), literal(0), base.clone()),
            (Op::Subtract, base.clone(), base.clone(), literal(0)),
            (Op::Multiply, base.clone(), literal(0), literal(0)),
            (Op::Multiply, base.clone(), literal(1), base.clone()),
        ] {
            let term = logical(op, &left, &right);
            assert!(
                graph.are_uint64_equal(&term, &expected),
                "{format:?} {op:?}: {term:?} != {expected:?}"
            );
            assert!(matches!(term.node(), KernelTermNode::MachineBinary { .. }));
        }
        assert!(graph.are_uint64_equal(&difference(1), &base));
        assert!(!graph.are_uint64_equal(&difference(2), &base));
        assert!(
            matches!(
                difference(1).node(),
                KernelTermNode::MachineBinary {
                    operator: Op::Subtract,
                    ..
                }
            ),
            "the comparison identity must not replace the term"
        );
    }
}

/// The four widenings of a 32-bit value to a 64-bit word, with the word each
/// makes of the 32-bit constant `value`: a signed source sign-extends, an
/// unsigned one zero-extends, whichever 64-bit format it names.
fn widenings_of(value: i32) -> [(Ty, Ty, u64); 4] {
    let signed = i64::from(value) as u64;
    let unsigned = u64::from(value as u32);
    [
        (Ty::Int32, Ty::Int64, signed),
        (Ty::Int32, Ty::UInt64, signed),
        (Ty::UInt32, Ty::UInt64, unsigned),
        (Ty::UInt32, Ty::Int64, unsigned),
    ]
}

/// A widening of a 32-bit class that holds a constant is that constant's
/// 64-bit word, whether the class learns its constant before or after the
/// widening is interned. A negative constant tells sign- from
/// zero-extension apart.
#[test]
fn a_widening_of_a_constant_class_is_its_extended_word() {
    let _session = VerificationSession::enter();
    for value in [0, 5, -3, i32::MIN] {
        for (source, destination, word) in widenings_of(value) {
            for learned_late in [false, true] {
                let x = int32_var(Variable(197_001));
                let widened = cast(source, destination, x.clone());
                let constant = int32_literal(value as u32);
                let mut graph = EqualityGraph::default();
                if learned_late {
                    assert!(
                        !graph.are_uint64_equal(&widened, &uint64_literal(word)),
                        "{source:?} -> {destination:?} of {value} before its fact"
                    );
                }
                graph.add_int32_equality(&x, &constant);
                assert!(
                    graph.are_uint64_equal(&widened, &uint64_literal(word)),
                    "{source:?} -> {destination:?} of {value}, learned late: {learned_late}"
                );
                let other = if word == i64::from(value) as u64 {
                    u64::from(value as u32)
                } else {
                    i64::from(value) as u64
                };
                if other != word {
                    assert!(
                        !graph.are_uint64_equal(&widened, &uint64_literal(other)),
                        "{source:?} -> {destination:?} of {value} took the other extension"
                    );
                }
            }
        }
    }
}

/// The folded word reaches a term only congruent to the widening's class:
/// with `a == b` and `(b & 1) == uint64(c)` for an `int32` `c == 0`, the
/// low bit of `a` is `0`
/// (`mdtests/a_low_bit_through_an_equal_word_takes_a_widened_constant.md`).
#[test]
fn a_folded_widening_reaches_a_congruent_term() {
    let _session = VerificationSession::enter();
    use crate::kernel::MachineBinaryOp as Op;
    let (a, b, c) = (
        var(Ty::UInt64, 197_101),
        var(Ty::UInt64, 197_102),
        int32_var(Variable(197_103)),
    );
    let bit = |word: &KernelTerm| binary(Ty::UInt64, Op::BitwiseAnd, word, &uint64_literal(1));
    let mut graph = EqualityGraph::default();
    graph.add_uint64_equality(&a, &b);
    graph.add_uint64_equality(&bit(&b), &cast(Ty::Int32, Ty::UInt64, c.clone()));
    assert!(!graph.are_uint64_equal(&bit(&a), &uint64_literal(0)));
    graph.add_int32_equality(&c, &int32_literal(0));
    assert!(graph.are_uint64_equal(&bit(&a), &uint64_literal(0)));
}

/// A class that holds an operation on its own unsigned reading, as `x` does
/// after `x == int64(uint64(x) - q)`, closes: the reading of the reading is
/// the reading (R-comp), so once the closure delays R-dist it meets one
/// operator, not a new one per firing. The equality still carries to the
/// reading.
#[test]
fn an_operation_on_a_class_s_own_reading_closes() {
    let _session = VerificationSession::enter();
    use crate::kernel::MachineBinaryOp as Op;
    for (index, op) in [Op::Add, Op::Subtract, Op::Multiply, Op::BitwiseXor]
        .into_iter()
        .enumerate()
    {
        let id = 197_200 + 2 * index as u64;
        let (x, q) = (var(Ty::Int64, id), var(Ty::UInt64, id + 1));
        let reading = legacy(E::UInt64FromInt64, &x);
        let result = binary(Ty::UInt64, op, &reading, &q);
        let (graph, work) = crate::instrumentation::measure_deterministic_work(|| {
            let mut graph = EqualityGraph::default();
            graph.add_uint64_equality(&x, &result);
            graph
        });
        assert!(work < 100_000, "{op:?}: {work}");
        assert!(
            graph.are_uint64_equal(&reading, &legacy(E::UInt64FromInt64, &result)),
            "{op:?}"
        );
        assert!(!graph.are_uint64_equal(&reading, &q), "{op:?}");
    }
}

/// Facts that make each class hold an operation on a conversion of a class
/// in the same cycle, at every pair of formats and every sign-free operator,
/// close in bounded work: R-comp folds a conversion of a conversion before
/// R-dist converts again.
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: over 30s in a debug build"]
fn cyclic_conversions_close_in_bounded_work() {
    let _session = VerificationSession::enter();
    use crate::kernel::MachineBinaryOp as Op;
    let formats = [
        Ty::Int8,
        Ty::UInt8,
        Ty::Int16,
        Ty::UInt16,
        Ty::Int32,
        Ty::UInt32,
        Ty::Int64,
        Ty::UInt64,
    ];
    let ops = [
        Op::Add,
        Op::Subtract,
        Op::Multiply,
        Op::BitwiseAnd,
        Op::BitwiseOr,
        Op::BitwiseXor,
    ];
    let mut id = 198_000;
    for (first, &outer) in formats.iter().enumerate() {
        for (second, &inner) in formats.iter().enumerate() {
            for length in 1..=5_usize {
                let cycle: Vec<Ty> = (0..length)
                    .map(|step| {
                        if step == 0 {
                            outer
                        } else {
                            formats[(first + 3 * step + second) % 8]
                        }
                    })
                    .collect();
                let variables: Vec<KernelTerm> = cycle
                    .iter()
                    .map(|format| {
                        id += 1;
                        var(*format, id)
                    })
                    .collect();
                let facts: Vec<(Ty, KernelTerm, KernelTerm)> = (0..length)
                    .map(|step| {
                        let next = (step + 1) % length;
                        id += 1;
                        let read = cast(cycle[next], inner, variables[next].clone());
                        let sum = binary(
                            inner,
                            ops[(first + second + step) % ops.len()],
                            &read,
                            &var(inner, id),
                        );
                        (
                            cycle[step],
                            variables[step].clone(),
                            cast(inner, cycle[step], sum),
                        )
                    })
                    .collect();
                let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
                    let mut terms = terms::TermClasses::default();
                    for (format, variable, value) in &facts {
                        add_typed_equality(
                            &mut terms,
                            crate::kernel::CarrierWidth::native(*format),
                            variable,
                            value,
                        );
                    }
                    for (index, variable) in variables.iter().enumerate() {
                        for destination in formats {
                            let read = cast(cycle[index], destination, variable.clone());
                            are_typed_equal(
                                &mut terms,
                                crate::kernel::CarrierWidth::native(destination),
                                &read,
                                &read,
                            );
                        }
                    }
                });
                assert!(
                    work < 60_000 * length,
                    "{outer:?} {inner:?} {length}: {work}"
                );
            }
        }
    }
}
