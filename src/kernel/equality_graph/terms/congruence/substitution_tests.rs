//! Substitution at every argument position, independent of evaluation.
//! The matrix uses both premise orders and a persistent sibling.
use super::root_bool_call_tests::mix_type;
use super::*;
use crate::kernel::test_terms::{int32_literal, int32_variable};
use crate::kernel::{
    Address, BooleanOperandView, KernelTerm, KernelTermImport, KernelType,
    MachineOperandView::Shared, Pointer, ProgramType, Variable,
};

fn value_node(graph: &mut TermClasses, root: &KernelTerm) -> (u64, MergeRule) {
    match root.ty() {
        KernelType::Bool => (
            graph
                .bool_operand_node(BooleanOperandView::Shared(root))
                .unwrap(),
            MergeRule::BoolEquality,
        ),
        KernelType::Integer => (
            graph.intern_shared_integer(&SharedIntegerTerm::from_root(root.clone())),
            MergeRule::IntegerEquality,
        ),
        KernelType::Program(ty)
            if let Some(format) = MachineIntegerType::from_program_type(*ty) =>
        {
            // Use the query entry point so selected read definitions
            // are registered before this test inspects the class.
            let [node] = graph.machine_classes(W::native(format), [Shared(root)]);
            (node, MergeRule::MachineEquality)
        }
        KernelType::Algebraic(_) => (
            graph.intern_algebraic_operand(AlgebraicOperand::Root(root)),
            MergeRule::AlgebraicEquality,
        ),
        KernelType::Program(ty) if KernelFloatType::from_program_type(*ty).is_some() => {
            (graph.intern_float(root), MergeRule::FloatIdentity)
        }
        other => panic!("missing test domain {other:?}"),
    }
}

/// Change just one input. Register before and after the premise in
/// separate branches. Only an equation in this branch can identify the
/// outputs. An equality of outputs alone cannot recover the premise.
fn check_substitution([a, b]: [&KernelTerm; 2], [left, right]: [&KernelTerm; 2]) {
    let mut graph = TermClasses::default();
    let (x, rule) = value_node(&mut graph, a);
    let (y, other) = value_node(&mut graph, b);
    assert_eq!(rule, other);
    let mut early = graph.clone();
    early.join(rule, (x, y));
    let (l, _) = value_node(&mut early, left);
    let (r, _) = value_node(&mut early, right);
    assert_eq!(early.root(l), early.root(r), "premise first for {left:?}");
    let (l, result) = value_node(&mut graph, left);
    let (r, _) = value_node(&mut graph, right);
    let mut reverse = graph.clone();
    graph.join(rule, (x, y));
    assert_eq!(
        graph.root(l),
        graph.root(r),
        "application first for {left:?}"
    );
    assert_ne!(
        reverse.root(l),
        reverse.root(r),
        "leaked equality for {left:?}"
    );
    reverse.join(result, (l, r));
    assert_ne!(
        reverse.root(x),
        reverse.root(y),
        "invalid converse for {left:?}"
    );
}

fn integer_variable(id: u64) -> KernelTerm {
    KernelTerm::variable(KernelType::Integer, Variable(id))
}

fn integer_add(a: KernelTerm, b: KernelTerm) -> KernelTerm {
    KernelTerm::integer_operation(crate::kernel::KernelIntegerOperator::Add, vec![a, b]).unwrap()
}

fn fold(names: [u64; 2], body: KernelTerm) -> KernelTerm {
    use crate::kernel::{KernelFold, KernelFoldIndex};
    let literal = |n: u32| KernelTerm::integer_literal(n.into());
    KernelFold::new(
        KernelFoldIndex::Integer,
        Variable(names[0]),
        Variable(names[1]),
        [literal(0), literal(4), literal(1), body],
    )
    .unwrap()
    .into_term()
}

#[test]
fn folds_capture_free_classes_and_use_lexical_positions_for_bound_occurrences() {
    let _session = crate::kernel::VerificationSession::enter();
    let [x, y] = [987_710, 987_711].map(integer_variable);
    let make = |names: [u64; 2], free: &KernelTerm| {
        fold(
            names,
            integer_add(
                integer_variable(names[0]),
                integer_add(free.clone(), integer_variable(names[1])),
            ),
        )
    };
    let a = make([1, 2], &x);
    let renamed = make([3, 4], &x);
    assert_ne!(a.id(), renamed.id(), "spelling survives abstraction");
    let mut graph = TermClasses::default();
    let [p, q] = [&a, &renamed].map(|v| value_node(&mut graph, v).0);
    assert_eq!(graph.root(p), graph.root(q));
    check_substitution([&x, &y], [&a, &make([3, 4], &y)]);
    // A free expression is a single capture. Its equality need not
    // be decomposable into equations between its children.
    let sum = integer_add(x.clone(), integer_variable(987_712));
    check_substitution([&sum, &y], [&make([1, 2], &sum), &make([3, 4], &y)]);

    let [x_node, y_node] = [&x, &y].map(|v| value_node(&mut graph, v).0);
    let inner = |outer, local, read| {
        fold(
            [outer, 6],
            fold(
                [local, 7],
                integer_add(integer_variable(read), integer_variable(7)),
            ),
        )
    };
    let shadow = inner(987_710, 987_710, 987_710);
    let alpha = inner(8, 9, 9);
    let outer = inner(8, 9, 8);
    let free = inner(8, 9, 987_711);
    let [s, a, o, f] = [&shadow, &alpha, &outer, &free].map(|v| value_node(&mut graph, v).0);
    graph.join(MergeRule::IntegerEquality, (x_node, y_node));
    assert_eq!(graph.root(s), graph.root(a));
    assert_ne!(graph.root(s), graph.root(o));
    assert_ne!(graph.root(s), graph.root(f));
    assert_ne!(graph.root(o), graph.root(f));
}

#[test]
fn machine_fold_bounds_seed_and_open_body_substitute_independently() {
    use crate::kernel::{KernelFold, KernelFoldIndex};
    let _session = crate::kernel::VerificationSession::enter();
    let var = |n| KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(n));
    let [x, y] = [987_720, 987_721].map(var);
    for position in 0..4 {
        let [a, b] = [&x, &y].map(|input| {
            let mut args = [var(10), var(11), var(12), var(13)];
            args[position] = input.clone();
            args[3] = KernelTerm::machine_binary_shared(
                MachineIntegerType::Int32,
                MachineBinaryOp::Add,
                [var(20), args[3].clone()],
            );
            KernelFold::new(KernelFoldIndex::Int32, Variable(20), Variable(21), args)
                .unwrap()
                .into_term()
        });
        check_substitution([&x, &y], [&a, &b]);
    }
}

#[test]
fn scope_uses_the_binding_namespace_and_keeps_the_observation_type() {
    use crate::kernel::{PureFunctionSignature, test_terms::int32_fold_node};
    let _session = crate::kernel::VerificationSession::enter();
    let program = |ty| KernelType::machine_integer(ty);
    let signature = |name: &str, input, output| {
        PureFunctionSignature::new(name.into(), vec![input], output).unwrap()
    };
    let convert = signature(
        "convert",
        program(MachineIntegerType::UInt32),
        program(MachineIntegerType::Int32),
    );
    let make = |item, occurrence| {
        let operand =
            int32_variable(occurrence).with_machine_observation_type(MachineIntegerType::UInt32);
        int32_fold_node(
            int32_literal(0),
            int32_literal(4),
            int32_literal(0),
            Variable(987_760),
            Variable(item),
            KernelTerm::call(&convert, vec![operand]).unwrap(),
        )
    };
    let mut graph = TermClasses::default();
    let [a, b, c] = [make(10, 10), make(20, 20), make(20, 10)]
        .each_ref()
        .map(|term| value_node(&mut graph, term).0);
    assert_eq!(graph.root(a), graph.root(b));
    assert_ne!(graph.root(a), graph.root(c));

    let observe = signature(
        "observe",
        program(MachineIntegerType::Int32),
        KernelType::Integer,
    );
    let [x, y] = [10, 20].map(int32_variable);
    let [left, right] = [&x, &y].map(|v| {
        fold(
            [10, 20],
            KernelTerm::call(&observe, vec![v.clone()]).unwrap(),
        )
    });
    check_substitution([&x, &y], [&left, &right]);
}

#[test]
fn a_read_under_a_fold_captures_only_free_address_operands() {
    use crate::kernel::LoadKind;
    use crate::kernel::test_terms::{int32_fold_node, scaled_int32_node};
    let _session = crate::kernel::VerificationSession::enter();
    let base = Address::symbolic(Variable(987_751));
    let memory = crate::kernel::SymbolicMemory::new().with_block(base.base.clone(), 64);
    let point = ProgramPoint::starting_at(&memory).for_exact_read();
    let make = |item: u64, index: &KernelTerm| {
        let cell = base.with_offset(scaled_int32_node(index.clone(), 4));
        // A bare descriptor lacks the four-byte access witness. It
        // could name the low word of a pointer-sized observation.
        let kind = LoadKind::Int32;
        let read =
            crate::kernel::eval::select_exact_scalar_cell(&point, &cell, kind, kind.byte_width())
                .scalar_operand(MachineIntegerType::Int32, kind);
        let body = KernelTerm::machine_binary_shared(
            MachineIntegerType::Int32,
            MachineBinaryOp::Add,
            [int32_variable(987_752), read],
        );
        int32_fold_node(
            int32_literal(0),
            int32_variable(987_753),
            int32_literal(0),
            Variable(987_752),
            Variable(item),
            body,
        )
    };
    let [x, y] = [987_754, 987_755].map(int32_variable);
    check_substitution([&x, &y], [&make(987_756, &x), &make(987_757, &y)]);
    // The same written load can also use the local item as its index.
    // An equation in the outer context cannot act on that occurrence.
    let mut graph = TermClasses::default();
    let [a, b] = [&x, &y].map(|v| value_node(&mut graph, v).0);
    graph.join(MergeRule::MachineEquality, (a, b));
    let bound = value_node(&mut graph, &make(987_754, &x)).0;
    let free = value_node(&mut graph, &make(987_754, &y)).0;
    let renamed = value_node(&mut graph, &make(987_755, &y)).0;
    assert_ne!(graph.root(bound), graph.root(free));
    assert_eq!(graph.root(bound), graph.root(renamed));
}

#[test]
fn pointer_match_fields_bind_a_complete_pointer_including_its_slice_length() {
    use crate::kernel::{
        AlgebraicValueType, CallbackSignature, KernelMatch, PureFunctionSignature, SliceElement,
    };
    for ty in [
        ProgramType::Int32Pointer,
        ProgramType::SlicePointer(SliceElement::UInt8),
        ProgramType::FunctionPointer(CallbackSignature::UNSPECIFIED),
    ] {
        let _session = crate::kernel::VerificationSession::enter();
        let scrutinee = KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(ty)]);
        let first = KernelTermImport::default().algebraic(&scrutinee);
        let pointer = |name| {
            let ProgramValue::Pointer(value) = ty.symbolic_binding(Variable(name)).unwrap() else {
                unreachable!()
            };
            value
        };
        let root = |value: &Pointer| KernelTerm::shared_pointer_value(value.shared().clone());
        let mut args = vec![KernelType::Program(ty), KernelType::Integer];
        if ty.is_slice_pointer() {
            args.push(KernelType::Program(ProgramType::UInt64));
        }
        let signature =
            PureFunctionSignature::new("pick".into(), args, KernelType::Integer).unwrap();
        let form = |name, occurrence: &Pointer, free: &KernelTerm| {
            let mut args = vec![root(occurrence), free.clone()];
            if let Some(len) = occurrence.element_count() {
                args.push(len.clone());
            }
            let body = KernelTerm::call(&signature, args).unwrap();
            KernelMatch::test_arm(
                first.clone(),
                vec![root(&pointer(name))],
                Default::default(),
                body,
            )
            .into_term()
        };
        let [x, y] = [987_775, 987_776].map(integer_variable);
        let [p, q] = [987_777, 987_778].map(pointer);
        let (a, b) = (form(987_777, &p, &x), form(987_778, &q, &y));
        check_substitution([&x, &y], [&a, &b]);
        let mut graph = TermClasses::default();
        graph.add_pointer_equality(&p, &q);
        let bound = value_node(&mut graph, &a).0;
        let free = value_node(&mut graph, &form(987_777, &q, &x)).0;
        assert_ne!(graph.root(bound), graph.root(free));
    }
}

#[test]
fn reading_from_a_bound_pointer_keeps_the_offset_and_the_version() {
    use crate::kernel::{
        AlgebraicValueType, KernelMatch, LoadKind, SymbolicMemory, test_terms::scaled_int32_node,
    };
    let _session = crate::kernel::VerificationSession::enter();
    let ty = ProgramType::Int32Pointer;
    let scrutinee = KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(ty)]);
    let first = KernelTermImport::default().algebraic(&scrutinee);
    let kind = LoadKind::Int32;
    let form = |point: &ProgramPoint, name, index: &KernelTerm| {
        let pointer = Pointer::new(Address::symbolic(Variable(name)), ty);
        let address = pointer
            .address()
            .with_offset(scaled_int32_node(index.clone(), 4));
        let read =
            crate::kernel::eval::select_exact_scalar_cell(point, &address, kind, kind.byte_width())
                .scalar_operand(MachineIntegerType::Int32, kind);
        let binding = KernelTerm::shared_pointer_value(pointer.shared().clone());
        KernelMatch::test_arm(first.clone(), vec![binding], Default::default(), read).into_term()
    };
    let memory = SymbolicMemory::new();
    let point = ProgramPoint::starting_at(&memory).for_exact_read();
    let other = ProgramPoint::starting_at(&memory).for_exact_read();
    let [x, y] = [987_779, 987_780].map(int32_variable);
    let a = form(&point, 987_781, &x);
    let b = form(&point, 987_782, &y);
    check_substitution([&x, &y], [&a, &b]);
    let mut graph = TermClasses::default();
    let c = form(&other, 987_781, &x);
    let [m, n] = [&a, &c].map(|root| value_node(&mut graph, root).0);
    assert_ne!(graph.root(m), graph.root(n));
}

#[test]
fn floating_matches_substitute_in_free_inputs_and_as_nested_arguments() {
    use crate::kernel::{
        AlgebraicValueType, FloatBinaryOperator, KernelMatch, PureFunctionSignature,
    };
    let _session = crate::kernel::VerificationSession::enter();
    for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
        let ty = KernelType::Program(format.program_type());
        let scrutinee =
            KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(format.program_type())]);
        let first = KernelTermImport::default().algebraic(&scrutinee);
        let at = |id| KernelTerm::variable(ty.clone(), Variable(id));
        let form = |name, free: &KernelTerm| {
            let body = KernelTerm::float_binary(
                format,
                FloatBinaryOperator::Add,
                [at(name), free.clone()],
            )
            .unwrap();
            KernelMatch::test_arm(first.clone(), vec![at(name)], Default::default(), body)
                .into_term()
        };
        let [x, y] = [987_765, 987_766].map(at);
        let (a, b) = (form(987_767, &x), form(987_768, &y));
        check_substitution([&x, &y], [&a, &b]);
        let read =
            PureFunctionSignature::new("sample".into(), vec![ty.clone()], KernelType::Integer)
                .unwrap();
        let [m, n] = [a, b].map(|arg| fold([1, 2], KernelTerm::call(&read, vec![arg]).unwrap()));
        check_substitution([&x, &y], [&m, &n]);
    }
}

/// Unlike an unknown scrutinee, learning a constructor also permits
/// substitution of its fields into the selected arm.
#[test]
fn a_float_match_reduces_only_with_a_constructor_witness() {
    use crate::kernel::{
        AlgebraicTerm, AlgebraicTermNode, AlgebraicValue, AlgebraicValueType, KernelMatch,
    };
    for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = format.program_type();
        let scrutinee = KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(ty)]);
        let field = ty.symbolic_binding(Variable(987_789)).unwrap();
        let witness = AlgebraicTerm {
            algebraic_type: scrutinee.algebraic_type.clone(),
            node: AlgebraicTermNode::Constructor {
                variant: "Arm".into(),
                fields: vec![AlgebraicValue::Program(field.clone())],
            },
        };
        let mut import = KernelTermImport::default();
        let variable = import.algebraic(&scrutinee);
        let binding = KernelTerm::variable(KernelType::Program(ty), Variable(987_790));
        let result =
            KernelMatch::test_arm(variable, vec![binding.clone()], Default::default(), binding)
                .into_term();
        let goal =
            KernelTerm::float_identity(format, [result, import.program_value(&field)]).unwrap();
        for early in [true, false] {
            let mut graph = crate::kernel::equality_graph::EqualityGraph::default();
            if !early {
                assert!(!graph.knows_bool_value(BooleanOperandView::Shared(&goal), true));
            }
            // Admission supplies the constructor witness as well as the
            // equation. A raw union carries no arm-selection evidence.
            assert!(graph.add_algebraic_equality(&scrutinee, &witness));
            assert!(graph.knows_bool_value(BooleanOperandView::Shared(&goal), true));
        }
    }
}

#[test]
fn match_congruence_is_independent_of_taking_an_arm() {
    use crate::kernel::{AlgebraicValueType, KernelMatch};
    let _session = crate::kernel::VerificationSession::enter();
    let scrutinee = KernelMatch::test_scrutinee(vec![AlgebraicValueType::Integer]);
    let first = KernelTermImport::default().algebraic(&scrutinee);
    let second = KernelTerm::variable(first.ty().clone(), Variable(987_732));
    let [x, y] = [987_730, 987_731].map(integer_variable);
    let arm = |target: &KernelTerm, name, free: &KernelTerm| {
        KernelMatch::test_arm(
            target.clone(),
            vec![integer_variable(name)],
            Default::default(),
            integer_add(integer_variable(name), free.clone()),
        )
        .into_term()
    };
    let a = arm(&first, 1, &x);
    let b = arm(&first, 2, &y);
    let c = arm(&second, 3, &x);
    check_substitution([&x, &y], [&a, &b]);
    check_substitution([&first, &second], [&a, &c]);
}

#[test]
fn machine_predicates_substitute_at_every_position() {
    use OverflowOperation::*;
    let _session = crate::kernel::VerificationSession::enter();
    for format in crate::kernel::machine_integer::FORMATS {
        let make =
            |ty, index| KernelTerm::variable(KernelType::machine_integer(ty), Variable(index));
        let x = make(format, 987_601);
        let y = make(format, 987_602);
        let z = make(format, 987_603);
        for i in 0..2 {
            for op in [Add, Subtract, Multiply, Divide, ShiftLeft] {
                let [a, b] = [&x, &y].map(|v| {
                    let mut args = [z.clone(), z.clone()];
                    args[i] = v.clone();
                    KernelTerm::boolean_overflow_raw(format, op, args)
                });
                check_substitution([&x, &y], [&a, &b]);
            }
            for relation in [CompareRelation::LessThan, CompareRelation::Equal] {
                let [a, b] = [&x, &y].map(|v| {
                    let mut args = [z.clone(), z.clone()];
                    args[i] = v.clone();
                    KernelTerm::boolean_comparison_raw(format, relation, args)
                });
                check_substitution([&x, &y], [&a, &b]);
            }
        }
        let [a, b] = [987_604, 987_605].map(|id| make(MachineIntegerType::UInt32, id));
        let [p, q] = [&a, &b]
            .map(|n| KernelTerm::boolean_overflow_raw(format, ShiftLeft, [z.clone(), n.clone()]));
        check_substitution([&a, &b], [&p, &q]);
    }
}

#[test]
fn float_identity_substitutes_but_ieee_comparison_is_only_a_predicate() {
    use crate::kernel::{
        ComparisonOperator as Op, FloatBinaryOperator as B, FloatClassification as Class,
    };
    let _session = crate::kernel::VerificationSession::enter();
    for (format, carrier, sign, nan) in [
        (
            KernelFloatType::Float32,
            MachineIntegerType::UInt32,
            1u128 << 31,
            0x7fc00001,
        ),
        (
            KernelFloatType::Float64,
            MachineIntegerType::UInt64,
            1u128 << 63,
            0x7ff8000000000001,
        ),
    ] {
        let ty = KernelType::Program(format.program_type());
        let [x, y, z] =
            [987_410, 987_411, 987_412].map(|id| KernelTerm::variable(ty.clone(), Variable(id)));
        for op in [B::Add, B::Subtract, B::Multiply, B::Divide] {
            for i in 0..2 {
                let [a, b] = [&x, &y].map(|v| {
                    KernelTerm::float_binary(
                        format,
                        op,
                        if i == 0 {
                            [v.clone(), z.clone()]
                        } else {
                            [z.clone(), v.clone()]
                        },
                    )
                    .unwrap()
                });
                check_substitution([&x, &y], [&a, &b]);
            }
        }
        let [a, b] =
            [&x, &y].map(|v| KernelTerm::float_classify(format, Class::Finite, v.clone()).unwrap());
        check_substitution([&x, &y], [&a, &b]);
        let [a, b] = [&x, &y].map(|v| {
            KernelTerm::numeric_float_convert(ProgramType::Int32, format.program_type(), v.clone())
                .unwrap()
        });
        check_substitution([&x, &y], [&a, &b]);

        let mut graph = TermClasses::default();
        let ieee = |a: &KernelTerm, b: &KernelTerm| {
            KernelTerm::float_compare(format, Op::Equal, [a.clone(), b.clone()]).unwrap()
        };
        let identity = |a: &KernelTerm, b: &KernelTerm| {
            KernelTerm::float_identity(format, [a.clone(), b.clone()]).unwrap()
        };
        let [zero, negative_zero, nan] =
            [0, sign, nan].map(|bits| format.written_literal(carrier, bits));
        graph.admit_float_predicate(&ieee(&zero, &negative_zero), true);
        assert!(!graph.knows_bool_condition(
            BooleanOperandView::Shared(&identity(&zero, &negative_zero)),
            true
        ));
        assert!(
            graph.knows_bool_condition(BooleanOperandView::Shared(&identity(&nan, &nan)), true)
        );
        assert!(!graph.knows_bool_condition(BooleanOperandView::Shared(&ieee(&nan, &nan)), true));
        graph.admit_float_predicate(&ieee(&x, &z), true);
        graph.admit_float_predicate(&identity(&x, &y), true);
        assert!(graph.knows_bool_condition(BooleanOperandView::Shared(&ieee(&y, &z)), true));
        assert!(!graph.knows_bool_condition(BooleanOperandView::Shared(&identity(&y, &z)), true));
    }
}

#[test]
fn a_call_keeps_its_declaration_across_changes_of_observation() {
    use crate::kernel::PureFunctionSignature;
    use MachineIntegerType::{Int32, UInt32};
    let _session = crate::kernel::VerificationSession::enter();
    let make = |ty| {
        let declaration = PureFunctionSignature::new(
            "projection".into(),
            vec![],
            KernelType::machine_integer(ty),
        )
        .unwrap();
        KernelTerm::call(&declaration, vec![]).unwrap()
    };
    let signed = make(Int32);
    let unsigned = make(UInt32);
    let observed = signed.with_machine_observation_type(UInt32);
    let mut graph = TermClasses::default();
    let [a, b, c] = [&signed, &unsigned, &observed].map(|root| value_node(&mut graph, root).0);
    assert_eq!(graph.root(a), graph.root(c));
    assert_ne!(graph.root(a), graph.root(b));
}

#[test]
fn fresh_declaration_substitutes_at_each_mixed_parameter() {
    use crate::kernel::PureFunctionSignature;
    let _session = crate::kernel::VerificationSession::enter();
    let parameters = vec![
        KernelType::Integer,
        KernelType::Program(ProgramType::Int32),
        KernelType::Algebraic(mix_type()),
        KernelType::Bool,
        KernelType::Program(ProgramType::UInt64),
        KernelType::Program(ProgramType::Float32),
    ];
    let arguments: Vec<_> = parameters
        .iter()
        .enumerate()
        .map(|(i, ty)| KernelTerm::variable(ty.clone(), Variable(987_200 + i as u64)))
        .collect();
    for ty in &parameters {
        let declaration =
            PureFunctionSignature::new("opaque_test".into(), parameters.clone(), ty.clone())
                .unwrap();
        let left = KernelTerm::call(&declaration, arguments.clone()).unwrap();
        for (position, param) in parameters.iter().enumerate() {
            let mut other = arguments.clone();
            other[position] = KernelTerm::variable(param.clone(), Variable(987_208));
            let right = KernelTerm::call(&declaration, other.clone()).unwrap();
            check_substitution([&arguments[position], &other[position]], [&left, &right]);
        }
    }
}

#[test]
fn every_conditional_input_substitutes_independently() {
    let _session = crate::kernel::VerificationSession::enter();
    for ty in [
        KernelType::Bool,
        KernelType::Integer,
        KernelType::Algebraic(mix_type()),
        KernelType::Program(ProgramType::Int32),
        KernelType::Program(ProgramType::UInt64),
        KernelType::Program(ProgramType::Float32),
    ] {
        let inputs = [
            KernelTerm::variable(KernelType::Bool, Variable(987_101)),
            KernelTerm::variable(ty.clone(), Variable(987_102)),
            KernelTerm::variable(ty, Variable(987_103)),
        ];
        let left = KernelTerm::conditional(inputs.clone()).unwrap();
        for position in 0..3 {
            let mut other = inputs.clone();
            other[position] =
                KernelTerm::variable(inputs[position].ty().clone(), Variable(987_104));
            let right = KernelTerm::conditional(other.clone()).unwrap();
            check_substitution([&inputs[position], &other[position]], [&left, &right]);
        }
    }
}

mod scaling_tests {
    include!(
        "../../../../scaling_tests/kernel/equality_graph/terms/congruence/substitution_tests.rs"
    );
}
