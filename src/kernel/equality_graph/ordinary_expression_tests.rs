use super::*;
use crate::kernel::MachineCastSpelling;
use crate::kernel::test_terms::{
    binary, click_call, int32_binary, int32_literal, int32_var, integer_observation,
    integer_to_machine, legacy_cast, machine_value, machine_variable, uint32_literal,
};
use crate::kernel::{
    BitvectorBinaryOp as B, BitvectorUnaryOp as U, CarrierWidth as W, IntegerTerm as I,
    MachineIntegerType as M, MachineOperandView as V,
};

/// The variable `v` at `format`.
fn word(format: M, v: u64) -> KernelTerm {
    machine_variable(format, Variable(v))
}

/// The format of a machine binary operator's operands.
fn binary_format(op: B) -> M {
    let B::Machine(format, _) = op else {
        panic!("a machine operator");
    };
    format
}

/// The bare operator node over two roots, the node `build_raw` builds.
fn build_binary(op: B, left: KernelTerm, right: KernelTerm) -> KernelTerm {
    let B::Machine(format, op) = op else {
        panic!("a machine operator");
    };
    binary(format, op, left, right)
}

/// The format a unary machine operator reads its operand at.
fn unary_source(op: U) -> M {
    match op {
        U::Machine(format, _) => format,
        U::Cast { from, .. } => from,
        _ => panic!("a machine operator"),
    }
}

/// The bare unary node over a root, the node `build_raw` builds.
fn build_unary(op: U, value: KernelTerm) -> KernelTerm {
    match op {
        U::Machine(format, op) => KernelTerm::machine_unary_shared(
            format,
            op,
            value.with_machine_observation_type(format),
        ),
        U::Cast {
            spelling: MachineCastSpelling::Generic,
            from,
            to,
        } => crate::kernel::test_terms::machine_cast(
            from,
            to,
            value.with_machine_observation_type(from),
        ),
        U::Cast { spelling, .. } => legacy_cast(spelling, value),
        _ => panic!("a machine operator"),
    }
}
fn binary_operations() -> Vec<B> {
    vec![
        B::Machine(
            crate::kernel::MachineIntegerType::Int32,
            crate::kernel::MachineBinaryOp::Add,
        ),
        B::Machine(
            crate::kernel::MachineIntegerType::Int32,
            crate::kernel::MachineBinaryOp::Subtract,
        ),
        B::Machine(
            crate::kernel::MachineIntegerType::Int32,
            crate::kernel::MachineBinaryOp::Multiply,
        ),
        B::Machine(
            crate::kernel::MachineIntegerType::Int32,
            crate::kernel::MachineBinaryOp::Divide,
        ),
        B::Machine(
            crate::kernel::MachineIntegerType::UInt32,
            crate::kernel::MachineBinaryOp::Divide,
        ),
        B::Machine(
            crate::kernel::MachineIntegerType::Int32,
            crate::kernel::MachineBinaryOp::Remainder,
        ),
        B::Machine(
            crate::kernel::MachineIntegerType::UInt32,
            crate::kernel::MachineBinaryOp::Remainder,
        ),
        B::Machine(
            crate::kernel::MachineIntegerType::Int32,
            crate::kernel::MachineBinaryOp::ShiftLeft,
        ),
        B::Machine(
            crate::kernel::MachineIntegerType::Int32,
            crate::kernel::MachineBinaryOp::ShiftRight,
        ),
        B::Machine(
            crate::kernel::MachineIntegerType::UInt32,
            crate::kernel::MachineBinaryOp::ShiftRight,
        ),
        B::Machine(
            crate::kernel::MachineIntegerType::Int32,
            crate::kernel::MachineBinaryOp::BitwiseAnd,
        ),
        B::Machine(
            crate::kernel::MachineIntegerType::Int32,
            crate::kernel::MachineBinaryOp::BitwiseOr,
        ),
        B::Machine(
            crate::kernel::MachineIntegerType::Int32,
            crate::kernel::MachineBinaryOp::BitwiseXor,
        ),
        B::Machine(MachineIntegerType::Int64, MachineBinaryOp::Add),
        B::Machine(MachineIntegerType::Int64, MachineBinaryOp::Subtract),
        B::Machine(MachineIntegerType::Int64, MachineBinaryOp::Multiply),
        B::Machine(MachineIntegerType::Int64, MachineBinaryOp::Divide),
        B::Machine(MachineIntegerType::Int64, MachineBinaryOp::Remainder),
        B::Machine(MachineIntegerType::Int64, MachineBinaryOp::ShiftLeft),
        B::Machine(MachineIntegerType::Int64, MachineBinaryOp::ShiftRight),
        B::Machine(MachineIntegerType::Int64, MachineBinaryOp::BitwiseAnd),
        B::Machine(MachineIntegerType::Int64, MachineBinaryOp::BitwiseOr),
        B::Machine(MachineIntegerType::Int64, MachineBinaryOp::BitwiseXor),
        B::Machine(MachineIntegerType::UInt64, MachineBinaryOp::Add),
        B::Machine(MachineIntegerType::UInt64, MachineBinaryOp::Subtract),
        B::Machine(MachineIntegerType::UInt64, MachineBinaryOp::Multiply),
        B::Machine(MachineIntegerType::UInt64, MachineBinaryOp::Divide),
        B::Machine(MachineIntegerType::UInt64, MachineBinaryOp::Remainder),
        B::Machine(MachineIntegerType::UInt64, MachineBinaryOp::ShiftLeft),
        B::Machine(MachineIntegerType::UInt64, MachineBinaryOp::ShiftRight),
        B::Machine(MachineIntegerType::UInt64, MachineBinaryOp::BitwiseAnd),
        B::Machine(MachineIntegerType::UInt64, MachineBinaryOp::BitwiseOr),
        B::Machine(MachineIntegerType::UInt64, MachineBinaryOp::BitwiseXor),
    ]
}
fn unary_operations() -> Vec<(U, bool, bool)> {
    let mut ops = vec![
        (
            U::Machine(
                crate::kernel::MachineIntegerType::Int32,
                crate::kernel::MachineUnaryOp::BitwiseNot,
            ),
            false,
            false,
        ),
        (
            U::Machine(MachineIntegerType::Int64, MachineUnaryOp::BitwiseNot),
            true,
            true,
        ),
        (
            U::Machine(MachineIntegerType::UInt64, MachineUnaryOp::BitwiseNot),
            true,
            true,
        ),
        (
            BitvectorUnaryOp::legacy_cast(MachineCastSpelling::Int64From32),
            false,
            true,
        ),
        (
            BitvectorUnaryOp::legacy_cast(MachineCastSpelling::UInt64From32),
            false,
            true,
        ),
        (
            BitvectorUnaryOp::legacy_cast(MachineCastSpelling::UInt32From64),
            true,
            false,
        ),
        (
            BitvectorUnaryOp::legacy_cast(MachineCastSpelling::Int64FromUInt32),
            false,
            true,
        ),
        (
            BitvectorUnaryOp::legacy_cast(MachineCastSpelling::UInt64FromInt32),
            false,
            true,
        ),
        (
            BitvectorUnaryOp::legacy_cast(MachineCastSpelling::UInt64FromInt64),
            true,
            true,
        ),
    ];
    for source in [M::Int8, M::UInt16, M::Int32, M::UInt32, M::Int64, M::UInt64] {
        for destination in [M::Int8, M::UInt16, M::Int32, M::UInt32, M::Int64, M::UInt64] {
            ops.push((
                U::Cast {
                    spelling: MachineCastSpelling::Generic,
                    from: source,
                    to: destination,
                },
                W::of_machine_type(source) == W::Bits64,
                W::of_machine_type(destination) == W::Bits64,
            ));
        }
    }
    ops
}
/// The width of two sides when either is an 8- or 16-bit value, which is
/// equated at its own width.
fn narrow_width(a: &KernelTerm, b: &KernelTerm) -> Option<W> {
    let width = |term: &KernelTerm| {
        let crate::kernel::KernelType::Program(program) = term.ty() else {
            return None;
        };
        let format = M::from_program_type(*program)?;
        matches!(format.format().bits(), 8 | 16).then(|| W::native(format))
    };
    width(a).or_else(|| width(b))
}
fn equal(graph: &EqualityGraph, a: &KernelTerm, b: &KernelTerm, wide: bool) -> bool {
    if let Some(width) = narrow_width(a, b) {
        let mut state = graph.state.lock().expect("equality graph");
        let [a, b] = state
            .terms
            .machine_classes(width, [V::Shared(a), V::Shared(b)]);
        return state.terms.class_root(a) == state.terms.class_root(b);
    }
    if wide {
        graph.are_uint64_equal(a, b)
    } else {
        graph.are_int32_equal(a, b)
    }
}
fn merge(graph: &mut EqualityGraph, a: &KernelTerm, b: &KernelTerm, wide: bool) {
    if let Some(width) = narrow_width(a, b) {
        let mut state = graph.state.lock().expect("equality graph");
        state
            .terms
            .add_machine_equality(width, [V::Shared(a), V::Shared(b)]);
        return;
    }
    if wide {
        graph.add_uint64_equality(a, b);
    } else {
        graph.add_int32_equality(a, b);
    }
}
#[test]
fn every_integer_operator_propagates_early_and_late_aliases() {
    let _session = crate::kernel::VerificationSession::enter();
    for early in [false, true] {
        for op in binary_operations() {
            let wide = !op.is_bitvector32();
            let f = binary_format(op);
            let a = build_binary(op, word(f, 940_001), word(f, 940_003));
            let b = build_binary(op, word(f, 940_002), word(f, 940_003));
            let mut graph = EqualityGraph::default();
            if !early {
                assert!(!equal(&graph, &a, &b, wide), "{op:?}");
            }
            let sibling = graph.clone();
            merge(&mut graph, &word(f, 940_001), &word(f, 940_002), wide);
            assert!(equal(&graph, &a, &b, wide), "{op:?} early={early}");
            assert!(!equal(&sibling, &a, &b, wide));
            if op.is_bitvector32() {
                let c = build_binary(op, word(f, 940_002), word(f, 940_004));
                assert!(!equal(&graph, &a, &c, wide));
                merge(&mut graph, &word(f, 940_003), &word(f, 940_004), false);
                assert!(equal(&graph, &a, &c, wide));
            }
        }
        for (op, source_wide, destination_wide) in unary_operations() {
            let f = unary_source(op);
            let a = build_unary(op, word(f, 940_011));
            let b = build_unary(op, word(f, 940_012));
            let mut graph = EqualityGraph::default();
            if !early {
                assert!(!equal(&graph, &a, &b, destination_wide));
            }
            // An 8- or 16-bit operand is a value of its width, equated at it
            // (`merge` reads the width from the operands' format).
            merge(
                &mut graph,
                &word(f, 940_011),
                &word(f, 940_012),
                source_wide,
            );
            assert!(
                equal(&graph, &a, &b, destination_wide),
                "{op:?} early={early}"
            );
        }
    }
}
#[test]
fn all_integer_argument_types_follow_model_aliases_without_losing_tags() {
    let _session = crate::kernel::VerificationSession::enter();
    let ty = super::algebraic_tests::model_type(
        "AllIntegerArgs",
        AlgebraicValueType::Program(ProgramType::Int32),
    );
    let x = super::algebraic_tests::variable(&ty, 940_021);
    let y = super::algebraic_tests::variable(&ty, 940_022);
    let arg = |ty: M, model: &AlgebraicTerm| {
        let inner = click_call(
            "inner",
            vec![PureFunctionArgument::algebraic(model.clone())],
            crate::kernel::DeclaredResultType::int32(),
        );
        // A 128-bit value admits a call only through its conversion.
        let inner = if ty.format().bits() == 128 {
            crate::kernel::test_terms::machine_cast(M::Int32, ty, inner)
        } else {
            inner
        };
        machine_value(ty, inner)
    };
    let call = |arg| {
        click_call(
            "outer",
            vec![PureFunctionArgument::Value(arg)],
            crate::kernel::DeclaredResultType::int32(),
        )
    };
    let mut graph = EqualityGraph::default();
    let types = [
        M::Int8,
        M::UInt8,
        M::Int16,
        M::UInt16,
        M::Int32,
        M::UInt32,
        M::Int64,
        M::UInt64,
        M::Int128,
        M::UInt128,
    ];
    for t in types {
        assert!(!graph.are_int32_equal(&call(arg(t, &x)), &call(arg(t, &y))));
    }
    graph.add_algebraic_equality(&x, &y);
    for t in types {
        assert!(
            graph.are_int32_equal(&call(arg(t, &x)), &call(arg(t, &y))),
            "{t:?}"
        );
        for other in types {
            if other != t {
                assert!(!graph.are_int32_equal(&call(arg(t, &x)), &call(arg(other, &y))));
            }
        }
    }
}
#[test]
fn casts_from_integer_share_aliases_and_preserve_conversion_identity() {
    let _session = crate::kernel::VerificationSession::enter();
    let x: crate::kernel::SharedIntegerTerm = I::Variable(Variable(940_031)).into();
    let y: crate::kernel::SharedIntegerTerm = I::Variable(Variable(940_032)).into();
    let cast = |value: crate::kernel::SharedIntegerTerm, destination| {
        integer_to_machine(destination, value)
    };
    let mut graph = EqualityGraph::default();
    assert!(!graph.are_int32_equal(&cast(x.clone(), M::Int32), &cast(y.clone(), M::Int32)));
    graph.add_integer_equality(&x, &y);
    for t in [M::Int8, M::UInt32, M::Int64, M::UInt64] {
        assert!(equal(
            &graph,
            &cast(x.clone(), t),
            &cast(y.clone(), t),
            W::of_machine_type(t) == W::Bits64
        ));
    }
    assert!(!graph.are_int32_equal(&cast(x.clone(), M::Int8), &cast(y.clone(), M::UInt8)));
    assert!(!graph.are_uint64_equal(
        &legacy_cast(MachineCastSpelling::Int64From32, word(M::Int32, 940_033)),
        &legacy_cast(MachineCastSpelling::UInt64From32, word(M::Int32, 940_033))
    ));
}
#[test]
fn machine_literal_aliases_reach_canonical_integer_observations() {
    let _session = crate::kernel::VerificationSession::enter();
    for t in [
        M::Int8,
        M::UInt8,
        M::Int16,
        M::UInt16,
        M::Int32,
        M::UInt32,
        M::Int64,
        M::UInt64,
    ] {
        for n in [-1i64, 0, 1, 127, 255, 32768, i64::from(u32::MAX)] {
            let integer = I::constant_i64(n);
            let Some(literal) = crate::kernel::MachineIntegerConstant::from_integer(
                t.format(),
                &num_bigint::BigInt::from(n),
            )
            .map(|c| crate::kernel::test_terms::machine_literal(t, c.bits())) else {
                continue;
            };
            for early in [false, true] {
                let mut graph = EqualityGraph::default();
                let observed = integer_observation(t, word(t, 940_041)).unwrap();
                if !early {
                    assert!(!graph.are_integer_equal(&observed, &integer));
                }
                merge(
                    &mut graph,
                    &word(t, 940_041),
                    &literal,
                    W::of_machine_type(t) == W::Bits64,
                );
                assert!(
                    graph.are_integer_equal(&observed, &integer),
                    "{t:?} {n} early={early}"
                );
            }
        }
    }
}

#[test]
fn nested_operators_register_the_pointer_arguments_they_use() {
    let _session = crate::kernel::VerificationSession::enter();
    let p = Address::symbolic(Variable(940_051));
    let q = Address::symbolic(Variable(940_052));
    let call = |pointer| {
        click_call(
            "pointer_getter",
            vec![PureFunctionArgument::Value(ProgramValue::Pointer(
                crate::kernel::Pointer::new(pointer, ProgramType::Int32Pointer),
            ))],
            crate::kernel::DeclaredResultType::int32(),
        )
    };
    let expression = |pointer| {
        use crate::kernel::MachineBinaryOp as Op;
        legacy_cast(
            MachineCastSpelling::UInt64From32,
            binary(
                M::Int32,
                Op::BitwiseAnd,
                binary(
                    M::Int32,
                    Op::Multiply,
                    call(pointer),
                    word(M::Int32, 940_053),
                ),
                int32_literal(7),
            ),
        )
    };
    let mut graph = EqualityGraph::default();
    let a = expression(p.clone());
    let b = expression(q.clone());
    assert!(!graph.are_uint64_equal(&a, &b));
    graph.add_equality(&p, &q);
    // A pure pointer argument includes its provenance and bounds. Numeric
    // address equality alone must not identify these function applications.
    assert!(!graph.are_uint64_equal(&a, &b));
    graph.add_pointer_equality(
        &crate::kernel::Pointer::new(p, ProgramType::Int32Pointer),
        &crate::kernel::Pointer::new(q, ProgramType::Int32Pointer),
    );
    assert!(graph.are_uint64_equal(&a, &b));
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/equality_graph/ordinary_expression_tests.rs");
}

/// A `uint32` constant is its word's `Constant` (rule K1): one e-graph
/// class, directly and as an operand, and distinct from other constants.
#[test]
fn a_uint32_constant_is_one_class_with_its_word() {
    let _session = crate::kernel::VerificationSession::enter();
    let graph = EqualityGraph::default();
    for bits in [0u32, 7, 0x7FFF_FFFF, 0x8000_0000, u32::MAX] {
        let word = int32_literal(bits);
        let formatted = uint32_literal(bits);
        assert!(graph.are_int32_equal(&word, &formatted), "{bits}");
        let x = int32_var(Variable(961_001));
        let xor = crate::kernel::MachineBinaryOp::BitwiseXor;
        assert!(
            graph.are_int32_equal(
                &int32_binary(xor, x.clone(), word.clone()),
                &int32_binary(xor, x, formatted.clone()),
            ),
            "{bits} as an operand"
        );
        assert!(
            !graph.are_int32_equal(&formatted, &int32_literal(bits.wrapping_add(1))),
            "{bits}"
        );
    }
}

#[test]
fn common_call_operands_register_complete_pointer_arguments() {
    use crate::kernel::{
        KernelTermExport, KernelTermImport, MachineOperandView as V, Pointer, SharedPureApplication,
    };
    let _session = crate::kernel::VerificationSession::enter();
    let p = Pointer::new(
        Address::symbolic(Variable(940_061)),
        ProgramType::Int32Pointer,
    );
    let q = Pointer::new(
        Address::symbolic(Variable(940_062)),
        ProgramType::Int32Pointer,
    );
    let call = |pointer: Pointer| {
        KernelTermImport::default().machine_call(
            M::Int32,
            &SharedPureApplication::intern_fixture(
                "common_pointer_getter".into(),
                vec![PureFunctionArgument::Value(ProgramValue::Pointer(pointer))],
            ),
        )
    };
    let (a, b) = (call(p.clone()), call(q.clone()));
    let exports = KernelTermExport::machine_export_count();
    let mut graph = EqualityGraph::default();
    assert!(!graph.are_int32_equal(V::Shared(&a), V::Shared(&b)));
    graph.add_equality(p.address(), q.address());
    assert!(!graph.are_int32_equal(V::Shared(&a), V::Shared(&b)));
    graph.add_pointer_equality(&p, &q);
    assert!(graph.are_int32_equal(V::Shared(&a), V::Shared(&b)));
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}
