//! Native 8- and 16-bit nodes: their constructors, widths and congruence.
use super::*;
use crate::kernel::test_terms::{machine_literal, machine_variable, read_root};
use crate::kernel::{
    CarrierWidth as W, KernelTermNode, MachineBinaryOp as Op, MachineIntegerType as Ty,
    MachineOperandView as V,
};

fn var(format: Ty, id: u64) -> KernelTerm {
    machine_variable(format, Variable(id))
}

/// A constant reduced modulo the width of its declared format.
fn constant(format: Ty, bits: u128) -> KernelTerm {
    machine_literal(format, bits & format.mask())
}

/// The integral conversion `machine_integer_cast` builds.
fn cast(source: Ty, destination: Ty, value: KernelTerm) -> KernelTerm {
    value
        .with_machine_observation_type(source)
        .checking_machine_cast(source, destination)
}

/// `left op right` at `format`, folded as `machine_binary` folds it.
fn binary(format: Ty, op: Op, left: KernelTerm, right: KernelTerm) -> KernelTerm {
    KernelTerm::machine_binary_folded(format, op, [V::Shared(&left), V::Shared(&right)])
}

/// Admits `left == right` between two native values of `width`.
fn add_typed_equality(
    terms: &mut terms::TermClasses,
    width: W,
    left: &KernelTerm,
    right: &KernelTerm,
) {
    terms.add_machine_equality(width, [V::Shared(left), V::Shared(right)]);
}

/// Whether two native values of `width` share a class.
fn are_typed_equal(
    terms: &mut terms::TermClasses,
    width: W,
    left: &KernelTerm,
    right: &KernelTerm,
) -> bool {
    let [left, right] = terms.machine_classes(width, [V::Shared(left), V::Shared(right)]);
    terms.class_root(left) == terms.class_root(right)
}

#[test]
fn observed_narrow_sums_compute_before_any_promotion_query() {
    use crate::kernel::{IntegerTerm as I, test_terms::integer_observation};
    let _session = crate::kernel::VerificationSession::enter();
    for (format, width) in [
        (Ty::UInt8, W::Bits8),
        (Ty::UInt16, W::Bits16),
        (Ty::Int8, W::Bits8),
        (Ty::Int16, W::Bits16),
    ] {
        for (order, existing) in [
            (None, false),
            (Some(0), false),
            (Some(1), false),
            (Some(0), true),
        ] {
            let graph = EqualityGraph::default();
            let mut state = graph.state.lock().expect("equality graph");
            let terms = &mut state.terms;
            let operands = [var(format, 1), var(format, 2)];
            let [left, right] = operands.clone();
            let sum = binary(format, Op::Add, left, right);
            let one = I::constant_i64(1);
            let result = I::add(integer_observation(format, sum).unwrap(), one.clone());
            let admit = |terms: &mut terms::TermClasses, index: usize| {
                let bits = [format.mask(), 1][index];
                add_typed_equality(terms, width, &operands[index], &constant(format, bits));
            };
            if let Some(late) = order {
                assert!(!terms.are_integer_equal(&result, &one));
                admit(terms, 1 - late);
                if existing {
                    // Exercise the reverse union: the left operand moves
                    // into a heavier class which already holds its literal.
                    let literal = constant(format, format.mask());
                    for alias in 3..7 {
                        add_typed_equality(terms, width, &var(format, alias), &literal);
                    }
                }
                assert!(!terms.are_integer_equal(&result, &one));
                admit(terms, late);
            } else {
                admit(terms, 0);
                admit(terms, 1);
            }
            assert!(
                terms.are_integer_equal(&result, &one),
                "{format:?} {order:?} existing={existing}"
            );
            assert!(!terms.are_integer_equal(&result, &I::constant_i64(257)));
        }
    }
}

#[test]
fn narrow_complement_and_shift_use_their_own_width_and_a_promoted_count() {
    let _session = crate::kernel::VerificationSession::enter();
    let graph = EqualityGraph::default();
    let mut state = graph.state.lock().expect("equality graph");
    let terms = &mut state.terms;
    let value = var(Ty::UInt8, 1);
    let count = var(Ty::Int32, 2);
    let complement = KernelTerm::machine_unary_folded(
        Ty::UInt8,
        crate::kernel::MachineUnaryOp::BitwiseNot,
        V::Shared(&value),
    );
    let shifted = binary(Ty::UInt8, Op::ShiftLeft, complement, count.clone());
    let expected = constant(Ty::UInt8, 0xfc);
    add_typed_equality(terms, W::Bits8, &value, &constant(Ty::UInt8, 1));
    assert!(!are_typed_equal(terms, W::Bits8, &shifted, &expected));
    add_typed_equality(terms, W::Bits32, &count, &constant(Ty::Int32, 1));
    assert!(are_typed_equal(terms, W::Bits8, &shifted, &expected));
    assert!(!are_typed_equal(
        terms,
        W::Bits8,
        &shifted,
        &constant(Ty::UInt8, 0xfe)
    ));
}

#[test]
fn narrow_constants_fold_modulo_their_width() {
    let _session = crate::kernel::VerificationSession::enter();
    let fold = |format, op, a, b| binary(format, op, constant(format, a), constant(format, b));
    assert_eq!(fold(Ty::UInt8, Op::Add, 200, 100), constant(Ty::UInt8, 44));
    assert_eq!(fold(Ty::Int8, Op::Subtract, 0, 1), constant(Ty::Int8, 0xff));
    assert_eq!(
        fold(Ty::UInt16, Op::Multiply, 300, 300),
        constant(Ty::UInt16, 90_000 % 65_536)
    );
    assert_eq!(
        fold(Ty::Int16, Op::BitwiseXor, 0xf0f0, 0xffff),
        constant(Ty::Int16, 0x0f0f)
    );
    assert_eq!(
        fold(Ty::UInt8, Op::ShiftLeft, 0x81, 1),
        constant(Ty::UInt8, 0x02)
    );
    // A count at or past the width is not folded, as at 32 bits.
    assert!(matches!(
        fold(Ty::UInt8, Op::ShiftLeft, 1, 8).node(),
        KernelTermNode::MachineBinary { .. }
    ));
    assert_eq!(
        KernelTerm::machine_unary_folded(
            Ty::UInt16,
            crate::kernel::MachineUnaryOp::BitwiseNot,
            V::Shared(&constant(Ty::UInt16, 1))
        ),
        constant(Ty::UInt16, 0xfffe)
    );
    // Two signednesses of one width are distinct constants of the same bits.
    assert_ne!(constant(Ty::Int8, 0xff), constant(Ty::UInt8, 0xff));
}

#[test]
fn a_narrow_operator_has_its_own_width() {
    let _session = crate::kernel::VerificationSession::enter();
    for (format, width) in [
        (Ty::Int8, W::Bits8),
        (Ty::UInt8, W::Bits8),
        (Ty::Int16, W::Bits16),
        (Ty::UInt16, W::Bits16),
    ] {
        let sum = binary(format, Op::Add, var(format, 1), constant(format, 1));
        assert_eq!(
            crate::kernel::term_width(crate::kernel::MachineOperandView::Shared(&sum)),
            Ok(Some(width)),
            "{format:?}"
        );
        // Division reads a sign and stays promoted.
        let quotient =
            crate::kernel::test_terms::binary(format, Op::Divide, var(format, 1), var(format, 2));
        assert!(
            crate::kernel::term_width(crate::kernel::MachineOperandView::Shared(&quotient))
                .is_err(),
            "{format:?}"
        );
    }
}

#[test]
fn narrow_operators_are_congruent_by_their_bits() {
    let _session = crate::kernel::VerificationSession::enter();
    for (signed, unsigned, width) in [
        (Ty::Int8, Ty::UInt8, W::Bits8),
        (Ty::Int16, Ty::UInt16, W::Bits16),
    ] {
        let graph = EqualityGraph::default();
        let mut state = graph.state.lock().expect("equality graph");
        let terms = &mut state.terms;
        let at = |format, a| binary(format, Op::Add, a, constant(format, 1));
        let [u1, u2] = [1, 2].map(|id| var(unsigned, id));
        let [s3, s4] = [3, 4].map(|id| var(signed, id));
        assert!(!are_typed_equal(
            terms,
            width,
            &at(unsigned, u1.clone()),
            &at(unsigned, u2.clone())
        ));
        add_typed_equality(terms, width, &u1, &u2);
        assert!(are_typed_equal(
            terms,
            width,
            &at(unsigned, u1),
            &at(unsigned, u2)
        ));
        // Congruence reads only the classes the facts joined.
        assert!(!are_typed_equal(
            terms,
            width,
            &at(signed, s3.clone()),
            &at(signed, s4.clone())
        ));
        add_typed_equality(terms, width, &s3, &s4);
        assert!(are_typed_equal(
            terms,
            width,
            &at(signed, s3),
            &at(signed, s4)
        ));
    }
}

/// A chain of `n` native narrow additions is interned with the same work
/// per node at every size, at each narrow width.
#[test]
fn narrow_operator_chains_intern_with_constant_work_per_node() {
    let _session = crate::kernel::VerificationSession::enter();
    for (format, width) in [
        (Ty::Int8, W::Bits8),
        (Ty::UInt8, W::Bits8),
        (Ty::Int16, W::Bits16),
        (Ty::UInt16, W::Bits16),
    ] {
        let sizes = [8_u64, 32, 128, 512];
        let mut samples = Vec::new();
        for size in sizes {
            // Keep term-bridge imports cold at every sample size.
            crate::kernel::clear_machine_observation_memo();
            let mut sum = var(format, 10_000);
            for index in 1..size {
                sum = binary(format, Op::Add, sum, var(format, 10_000 + index));
            }
            let other = var(format, 90_000 + size);
            let graph = EqualityGraph::default();
            let mut state = graph.state.lock().expect("equality graph");
            let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
                add_typed_equality(&mut state.terms, width, &sum, &other);
            });
            samples.push(work);
        }
        let step =
            |i: usize| (samples[i + 1] - samples[i]) as f64 / (sizes[i + 1] - sizes[i]) as f64;
        for i in 1..sizes.len() - 1 {
            assert_eq!(step(i), step(0), "{format:?}: {samples:?}");
        }
        // A bare chain is interned with a small constant per node: no
        // relation that only a widening or a narrowing of the chain needs
        // (rule N) fires on it (about 9.5 units per node, 2026-11-02).
        assert!(step(0) <= 16.0, "{format:?}: {samples:?}");
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/equality_graph/narrow_tests.rs");
}

fn narrow_stored_value(format: Ty, bits: u128) -> ProgramValue {
    let value = constant(format, bits);
    match format {
        Ty::Int8 => {
            ProgramValue::Int8(crate::kernel::RetainedInt8::from_exact_root(&value).unwrap())
        }
        Ty::UInt8 => {
            ProgramValue::UInt8(crate::kernel::RetainedUInt8::from_exact_root(&value).unwrap())
        }
        Ty::Int16 => {
            ProgramValue::Int16(crate::kernel::RetainedInt16::from_exact_root(&value).unwrap())
        }
        Ty::UInt16 => {
            ProgramValue::UInt16(crate::kernel::RetainedUInt16::from_exact_root(&value).unwrap())
        }
        _ => unreachable!(),
    }
}

fn narrow_equal(graph: &EqualityGraph, format: Ty, left: &KernelTerm, right: &KernelTerm) -> bool {
    graph.knows_machine_comparison(
        format,
        CompareRelation::Equal,
        [left, right].map(crate::kernel::MachineOperandView::Shared),
        true,
    )
}

fn narrow_equal_views(
    graph: &EqualityGraph,
    format: Ty,
    left: crate::kernel::MachineOperandView<'_>,
    right: crate::kernel::MachineOperandView<'_>,
) -> bool {
    graph.are_integer_equal(
        &crate::kernel::IntegerTerm::Machine(left.retain(format)),
        &crate::kernel::IntegerTerm::Machine(right.retain(format)),
    )
}

fn check_narrow_store_equation(format: Ty) {
    use crate::kernel::VerificationSession;
    let _session = VerificationSession::enter();
    for aliased in [false, true] {
        let pointer = Address::new("narrow".into(), AddressOffset::constant(0));
        let query = if aliased {
            Address::symbolic(Variable(993201))
        } else {
            pointer.clone()
        };
        let bits = if format.bits() == 8 { 0xf1 } else { 0xff01 };
        let value = narrow_stored_value(format, bits);
        let stored = constant(format, bits);
        let kind = LoadKind::of_value(&value).unwrap();
        let memory = intern_memory(
            SymbolicMemory::new()
                .with_block("narrow", 8)
                .store(pointer.clone(), value.clone()),
        );
        let read = read_root(
            format,
            ProgramPoint::at(&memory),
            Box::new(query.clone()),
            kind,
        );
        let shared = read.clone();
        let empty = PureFactContext::new().assume_condition_field(
            StoredConditionTerm::address_equal(&pointer.clone(), &query.clone()),
            true,
        );
        assert!(
            !narrow_equal_views(
                &empty.equality_graph,
                format,
                V::Shared(&shared),
                V::Shared(&stored)
            ),
            "shared {format:?}, alias={aliased}: a read must not import its cached value"
        );
        assert!(
            !narrow_equal(&empty.equality_graph, format, &read, &stored),
            "native {format:?}, alias={aliased}: a read must not import its cached value"
        );
        let equation =
            crate::kernel::memory_history::store_value_equation(memory.memory(), &pointer, &value)
                .unwrap();
        let established = empty.clone().assume_proposition(equation.clone());
        assert!(
            narrow_equal(&established.equality_graph, format, &read, &stored),
            "{format:?}, alias={aliased}: explicit equation"
        );
        assert!(narrow_equal_views(
            &established.equality_graph,
            format,
            V::Shared(&shared),
            V::Shared(&stored)
        ));
        assert!(!narrow_equal(&empty.equality_graph, format, &read, &stored));
        if aliased {
            let before_alias = PureFactContext::new().assume_proposition(equation);
            assert!(!narrow_equal(
                &before_alias.equality_graph,
                format,
                &read,
                &stored
            ));
            let after_alias = before_alias.assume_condition_field(
                StoredConditionTerm::address_equal(&pointer.clone(), &query.clone()),
                true,
            );
            assert!(narrow_equal(
                &after_alias.equality_graph,
                format,
                &read,
                &stored
            ));
        }
        let new_value = narrow_stored_value(format, 4);
        let after = intern_memory(
            memory
                .memory()
                .clone()
                .store(pointer.clone(), new_value.clone()),
        );
        let new_read = read_root(format, ProgramPoint::at(&after), Box::new(query), kind);
        assert!(!narrow_equal(
            &established.equality_graph,
            format,
            &new_read,
            &constant(format, 4)
        ));
        let updated = established.assume_proposition(
            crate::kernel::memory_history::store_value_equation(
                after.memory(),
                &pointer,
                &new_value,
            )
            .unwrap(),
        );
        assert!(narrow_equal(
            &updated.equality_graph,
            format,
            &new_read,
            &constant(format, 4)
        ));
        assert!(!narrow_equal(
            &updated.equality_graph,
            format,
            &new_read,
            &stored
        ));
        assert!(narrow_equal(
            &updated.equality_graph,
            format,
            &read,
            &stored
        ));
    }
}

#[test]
fn int8_read_requires_store_equation() {
    check_narrow_store_equation(Ty::Int8);
}
#[test]
fn uint8_read_requires_store_equation() {
    check_narrow_store_equation(Ty::UInt8);
}
#[test]
fn int16_read_requires_store_equation() {
    check_narrow_store_equation(Ty::Int16);
}
#[test]
fn uint16_read_requires_store_equation() {
    check_narrow_store_equation(Ty::UInt16);
}
