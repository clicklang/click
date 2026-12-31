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
    let value = match root.ty() {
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
        KernelType::Program(ty) if ty.is_pointer() => (
            graph.intern_pointer_argument(&root.pointer_payload().unwrap().export().unwrap()),
            MergeRule::PointerEquality,
        ),
        other => panic!("missing test domain {other:?}"),
    };
    // Query entry points close the definitions of nested pointer calls
    // and selected reads before asking for the class representative.
    graph.register_pending_loads();
    value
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
        AlgebraicValueType, CallbackSignature, KernelMatch, PureFunctionSignature,
    };
    for ty in [
        ProgramType::Int32.ptr(),
        ProgramType::UInt8.slice().ptr(),
        ProgramType::Function(CallbackSignature::UNSPECIFIED).ptr(),
    ] {
        let _session = crate::kernel::VerificationSession::enter();
        let scrutinee = KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(ty)]);
        let first = KernelTermImport::default().algebraic(&scrutinee);
        let pointer = |name| match_pointer(ty, name);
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

fn fold_over_pointer(item: u64, width: &KernelTerm, index: &KernelTerm) -> KernelTerm {
    use crate::kernel::test_terms::{int32_fold_node, scaled_int32_node};
    use crate::kernel::{PureFunctionSignature, SubobjectBounds};
    let start = Address::symbolic(Variable(987_790));
    let cell = start.with_offset(scaled_int32_node(index.clone(), 4));
    let pointer = Pointer::new(cell, ProgramType::Int32.ptr())
        .with_bounds(Some(SubobjectBounds::new(start, width)));
    let arg = KernelTerm::shared_pointer_value(pointer.shared().clone());
    let signature = PureFunctionSignature::new(
        "observe".into(),
        vec![arg.ty().clone()],
        KernelType::Program(ProgramType::Int32),
    )
    .unwrap();
    int32_fold_node(
        int32_literal(4),
        int32_literal(9),
        int32_literal(0),
        Variable(987_791),
        Variable(item),
        KernelTerm::call(&signature, vec![arg]).unwrap(),
    )
}

#[test]
fn pointer_bounds_and_displacements_use_the_fold_scope() {
    use crate::kernel::{Proposition, PureFactContext, StoredMachineTerm};
    let _session = crate::kernel::VerificationSession::enter();
    let [x, y, i, j] = [987_792, 987_793, 10, 20].map(int32_variable);
    for [a, b] in [
        [fold_over_pointer(10, &i, &x), fold_over_pointer(20, &j, &y)],
        [fold_over_pointer(10, &x, &i), fold_over_pointer(20, &y, &j)],
    ] {
        check_substitution([&x, &y], [&a, &b]);
    }

    // Replay through the proof context. A fact about the free name i
    // cannot turn a varying subobject width into the constant four.
    let equation = |a, b| {
        let [a, b] = [a, b].map(|t| StoredMachineTerm::from_root(t).unwrap());
        Proposition::condition_is(a.compare(CompareRelation::Equal, &b).unwrap(), true)
    };
    let fact = |name, width: &KernelTerm| {
        equation(
            fold_over_pointer(name, width, &int32_literal(0)),
            int32_literal(17),
        )
    };
    let ctx = PureFactContext::new().assume_proposition(fact(10, &i));
    assert!(ctx.contains_known(&fact(20, &j)));
    let ctx = ctx.assume_proposition(equation(i.clone(), int32_literal(4)));
    assert!(!ctx.contains_known(&fact(10, &int32_literal(4))));
    assert!(!ctx.contains_known(&fact(20, &i)));
    assert!(ctx.contains_known(&fact(20, &j)));
}

#[test]
fn native_application_counts_keep_pointer_widths_in_scope() {
    use crate::kernel::{KernelFold, KernelFoldIndex, PureFunctionSignature, SubobjectBounds};
    let _session = crate::kernel::VerificationSession::enter();
    // The slice length descriptor stores an application rather than
    // expression children. Its pointer argument can still mention the item.
    let make = |item, width: &KernelTerm| {
        let addr = Address::symbolic(Variable(987_782));
        let p = Pointer::new(addr.clone(), ProgramType::Int32.ptr())
            .with_bounds(Some(SubobjectBounds::new(addr, width)));
        let application =
            SharedPureApplication::intern("slice".into(), vec![A::from(ProgramValue::Pointer(p))]);
        let count = KernelTerm::application_count(&application);
        let f = PureFunctionSignature::new(
            "size".into(),
            vec![count.ty().clone()],
            KernelType::Integer,
        )
        .unwrap();
        let body = KernelTerm::call(&f, vec![count]).unwrap();
        KernelFold::new(
            KernelFoldIndex::Int32,
            Variable(0),
            Variable(item),
            [
                int32_literal(4),
                int32_literal(9),
                KernelTerm::integer_literal(0.into()),
                body,
            ],
        )
        .unwrap()
        .into_term()
    };
    let [x, y] = [10, 20].map(int32_variable);
    check_substitution([&x, &y], [&make(30, &x), &make(30, &y)]);
    let mut graph = TermClasses::default();
    let [a, b] = [&x, &y].map(|v| value_node(&mut graph, &make(10, v)).0);
    graph.add_machine_equality(W::Bits32, [Shared(&x), Shared(&y)]);
    assert_ne!(graph.root(a), graph.root(b));
}

#[test]
fn pointer_predicates_under_a_fold_keep_each_operand_and_its_domain() {
    use crate::kernel::StoredConditionTerm as Condition;
    use crate::kernel::test_terms::{int32_fold_node, scaled_int32_node};
    let _session = crate::kernel::VerificationSession::enter();
    let [x, y] = [987_794, 987_795].map(int32_variable);
    let base = Address::symbolic(Variable(987_796));
    let ty = ProgramType::Int32.ptr();
    let root = |p: &Pointer| KernelTerm::shared_pointer_value(p.shared().clone());
    let choice = |p: &Pointer| {
        let guard = Condition::variable(Variable(987_797));
        let null = Pointer::new(Address::null(), ty);
        KernelTerm::conditional([guard.kernel_operand(), root(p), root(&null)]).unwrap()
    };
    let make = |item, free: &KernelTerm| {
        let [a, b] = [int32_variable(item), free.clone()]
            .map(|index| Pointer::new(base.with_offset(scaled_int32_node(index, 4)), ty));
        let [left, right] = [&a, &b].map(|p| p.address());
        [
            Condition::written_offset_equal(&left.offset, &right.offset),
            Condition::written_address_equal(left, right),
            Condition::written_pointer_equal(&a, &b),
            Condition::pointer_terms([choice(&a), root(&b)]).unwrap(),
            Condition::pointer_terms([root(&a), choice(&b)]).unwrap(),
        ]
        .map(|condition| {
            let body = KernelTerm::bool_cast(MachineIntegerType::Int32, condition.kernel_operand())
                .unwrap();
            int32_fold_node(
                int32_literal(0),
                int32_literal(8),
                int32_literal(1),
                Variable(987_798),
                Variable(item),
                body,
            )
        })
    };
    for (a, b) in make(10, &x).into_iter().zip(make(20, &y)) {
        check_substitution([&x, &y], [&a, &b]);
    }
}

#[test]
fn a_free_slice_count_does_not_capture_a_shadowed_one() {
    use crate::kernel::{KernelFold, KernelFoldIndex, PureFunctionSignature};
    let _session = crate::kernel::VerificationSession::enter();
    let var = |id| KernelTerm::variable(KernelType::Program(ProgramType::UInt64), Variable(id));
    let fold = |item, count| {
        let p = Pointer::new(
            Address::symbolic(Variable(987_799)),
            ProgramType::Int32.ptr(),
        )
        .with_element_count(count);
        let arg = KernelTerm::shared_pointer_value(p.shared().clone());
        let signature = PureFunctionSignature::new(
            "measure".into(),
            vec![arg.ty().clone()],
            KernelType::Integer,
        )
        .unwrap();
        let body = KernelTerm::call(&signature, vec![arg]).unwrap();
        KernelFold::new(
            KernelFoldIndex::UInt64,
            Variable(0),
            Variable(item),
            [
                var(50),
                var(51),
                KernelTerm::integer_literal(0.into()),
                body,
            ],
        )
        .unwrap()
        .into_term()
    };
    let mut graph = TermClasses::default();
    let [a, b, c] = [fold(10, var(10)), fold(20, var(20)), fold(10, var(20))]
        .each_ref()
        .map(|t| value_node(&mut graph, t).0);
    graph.add_machine_equality(W::Bits64, [Shared(&var(10)), Shared(&var(20))]);
    assert_eq!(graph.root(a), graph.root(b));
    assert_ne!(graph.root(a), graph.root(c));
}

#[test]
fn reading_from_a_bound_pointer_keeps_the_offset_and_the_version() {
    use crate::kernel::{
        AlgebraicValueType, KernelMatch, LoadKind, SymbolicMemory, test_terms::scaled_int32_node,
    };
    let _session = crate::kernel::VerificationSession::enter();
    let ty = ProgramType::Int32.ptr();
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

fn match_pointer(ty: ProgramType, id: u64) -> Pointer {
    let ProgramValue::Pointer(pointer) = ty.symbolic_binding(Variable(id)).unwrap() else {
        unreachable!()
    };
    pointer
}

fn pointer_arm(scrutinee: KernelTerm, binding: &Pointer, body: &Pointer) -> KernelTerm {
    let root = |p: &Pointer| KernelTerm::shared_pointer_value(p.shared().clone());
    crate::kernel::KernelMatch::test_arm(
        scrutinee,
        vec![root(binding)],
        Default::default(),
        root(body),
    )
    .into_program_result()
}

#[test]
fn pointer_matches_select_complete_values_only_with_a_constructor_witness() {
    use crate::kernel::{
        AlgebraicTerm, AlgebraicTermNode, AlgebraicValue, AlgebraicValueType, CallbackSignature,
        KernelMatch,
    };
    for ty in [
        ProgramType::Int32.ptr(),
        ProgramType::UInt8.slice().ptr(),
        ProgramType::Function(CallbackSignature::UNSPECIFIED).ptr(),
    ] {
        let _session = crate::kernel::VerificationSession::enter();
        let scrutinee = KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(ty)]);
        let [field, binding] = [987_860, 987_861].map(|id| match_pointer(ty, id));
        let witness = AlgebraicTerm {
            algebraic_type: scrutinee.algebraic_type.clone(),
            node: AlgebraicTermNode::Constructor {
                variant: "Arm".into(),
                fields: vec![AlgebraicValue::Program(ProgramValue::Pointer(
                    field.clone(),
                ))],
            },
        };
        let input = KernelTermImport::default().algebraic(&scrutinee);
        let term = pointer_arm(input, &binding, &binding);
        let result = term.pointer_payload().unwrap().export().unwrap();
        for early in [true, false] {
            let mut graph = TermClasses::default();
            if !early {
                assert!(!graph.pointer_values_equal(&result, &field));
            }
            let mut sibling = graph.clone();
            assert!(graph.add_algebraic_equality(
                AlgebraicOperand::Written(&scrutinee),
                AlgebraicOperand::Written(&witness),
            ));
            assert!(
                graph.pointer_values_equal(&result, &field),
                "{ty:?}, early = {early}"
            );
            assert!(!sibling.pointer_values_equal(&result, &field));
            assert!(!graph.pointer_values_equal(&result, &binding));
            if !ty.is_function_pointer() {
                assert!(!graph.pointer_values_equal(&result, &field.clone().with_root_bounds()));
            }
            if ty.is_slice_pointer() {
                let count = KernelTerm::variable(
                    KernelType::Program(ProgramType::UInt64),
                    Variable(987_862),
                );
                assert!(!graph.pointer_values_equal(
                    &result,
                    &field.clone().with_replaced_element_count(count)
                ));
            }
        }
    }
}

#[test]
fn pointer_matches_substitute_free_inputs_and_respect_nested_binders() {
    use crate::kernel::{AlgebraicTermNode, AlgebraicValueType, KernelMatch};
    for ty in [ProgramType::Int32.ptr(), ProgramType::UInt8.slice().ptr()] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut term = KernelMatch::test_scrutinee(vec![AlgebraicValueType::Program(ty)]);
        let mut import = KernelTermImport::default();
        let x = import.algebraic(&term);
        term.node = AlgebraicTermNode::Variable(Variable(987_863));
        let y = import.algebraic(&term);
        let [p, q, r] = [987_864, 987_865, 987_866].map(|id| match_pointer(ty, id));
        let (a, b) = (
            pointer_arm(x.clone(), &p, &p),
            pointer_arm(y.clone(), &q, &q),
        );
        check_substitution([&x, &y], [&a, &b]);
        let [left, right] = [&p, &q].map(|free| pointer_arm(x.clone(), &r, free));
        let [u, v] = [&p, &q].map(|p| KernelTerm::shared_pointer_value(p.shared().clone()));
        check_substitution([&u, &v], [&left, &right]);
        let outer = |binding: &Pointer, selected: &Pointer| {
            let inner = pointer_arm(x.clone(), &r, selected);
            pointer_arm(
                x.clone(),
                binding,
                &inner.pointer_payload().unwrap().export().unwrap(),
            )
        };
        let mut graph = TermClasses::default();
        let [bound, renamed, free] = [outer(&p, &p), outer(&q, &q), outer(&q, &p)]
            .each_ref()
            .map(|root| value_node(&mut graph, root).0);
        graph.add_pointer_equality(&p, &q);
        assert_eq!(graph.root(bound), graph.root(renamed));
        assert_ne!(graph.root(bound), graph.root(free));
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
fn typed_pointer_call_arguments_substitute_without_selecting_a_path() {
    use crate::kernel::{
        Proposition, PureFactContext, PureFunctionSignature, StoredConditionTerm, StoredMachineTerm,
    };
    let _session = crate::kernel::VerificationSession::enter();
    let ty = ProgramType::Int32.ptr();
    let variable = |id| KernelTerm::variable(KernelType::Program(ty), Variable(id));
    let [p, q, r] = [987_815, 987_816, 987_817].map(variable);
    let guard = StoredConditionTerm::variable(Variable(987_818));
    let chosen = |input: &KernelTerm| {
        KernelTerm::conditional([guard.kernel_operand(), input.clone(), r.clone()]).unwrap()
    };
    let f = PureFunctionSignature::new(
        "probe".into(),
        vec![p.ty().clone()],
        KernelType::Program(ProgramType::Int32),
    )
    .unwrap();
    let claim = |argument| {
        let result = KernelTerm::call(&f, vec![argument]).unwrap();
        let value = StoredMachineTerm::from_root(result).unwrap();
        Proposition::condition_is(
            value
                .compare(CompareRelation::Equal, &17u32.into())
                .unwrap(),
            true,
        )
    };
    let [left, right] = [&p, &q].map(|v| v.pointer_payload().unwrap().export().unwrap());
    let alias = StoredConditionTerm::address_equal(left.address(), right.address());
    let equality = StoredConditionTerm::logical_pointer_equal(&left, &right);
    for [a, b] in [[p.clone(), q.clone()], [chosen(&p), chosen(&q)]] {
        let (input, goal) = (claim(a), claim(b));
        let base = PureFactContext::new().assume_proposition(input.clone());
        assert!(
            !base
                .clone()
                .assume_condition(alias.clone(), true)
                .contains_known(&goal)
        );
        for facts in [
            base.clone().assume_condition(equality.clone(), true),
            PureFactContext::new()
                .assume_condition(equality.clone(), true)
                .assume_proposition(input),
        ] {
            assert!(facts.contains_known(&goal));
            assert_eq!(facts.decide(&guard), None);
        }
        assert!(!base.contains_known(&goal));
    }
}

#[test]
fn fact_registration_accepts_typed_names_and_choices_in_a_call_slot() {
    use crate::kernel::{
        CallbackSignature, Proposition, PureFactContext, PureFunctionSignature,
        StoredConditionTerm, StoredMachineTerm, TypeParameterName,
    };
    let _session = crate::kernel::VerificationSession::enter();
    let [c, d] = [987_820, 987_821].map(|id| StoredConditionTerm::variable(Variable(id)));
    let equal = StoredConditionTerm::boolean_equal_raw(c.clone(), d.clone());
    for ty in [
        KernelType::Bool,
        KernelType::Integer,
        KernelType::Algebraic(mix_type()),
        KernelType::Program(ProgramType::Bool),
        KernelType::Program(ProgramType::Parameter(TypeParameterName::intern("T"))),
        KernelType::Program(ProgramType::Float32),
        KernelType::Program(ProgramType::Float64),
        KernelType::Program(ProgramType::UInt8),
        KernelType::Program(ProgramType::UInt128),
        KernelType::Program(ProgramType::Int32.ptr()),
        KernelType::Program(ProgramType::UInt8.slice().ptr()),
        KernelType::Program(ProgramType::Function(CallbackSignature::UNSPECIFIED).ptr()),
    ] {
        let [a, b] = [987_822, 987_823].map(|id| KernelTerm::variable(ty.clone(), Variable(id)));
        let choice = |guard: &StoredConditionTerm| {
            KernelTerm::written_conditional([guard.kernel_operand(), a.clone(), b.clone()]).unwrap()
        };
        for result in [
            KernelType::Program(ProgramType::Int32),
            KernelType::Integer,
            KernelType::Bool,
        ] {
            let f = PureFunctionSignature::new(
                "identity_test".into(),
                vec![ty.clone()],
                result.clone(),
            )
            .unwrap();
            let claim = |arg| {
                let value = KernelTerm::call(&f, vec![arg]).unwrap();
                let test = match result {
                    KernelType::Bool => StoredConditionTerm::from_root(value).unwrap(),
                    KernelType::Integer => StoredConditionTerm::from_root(
                        KernelTerm::integer_comparison(
                            crate::kernel::IntegerComparisonOperator::Equal,
                            [value, KernelTerm::integer_literal(17.into())],
                        )
                        .unwrap(),
                    )
                    .unwrap(),
                    _ => StoredMachineTerm::from_root(value)
                        .unwrap()
                        .compare(CompareRelation::Equal, &17u32.into())
                        .unwrap(),
                };
                Proposition::condition_is(test, true)
            };
            let facts = PureFactContext::new().assume_proposition(claim(a.clone()));
            assert!(
                !facts.contains_known(&claim(b.clone())),
                "{ty:?} -> {result:?}"
            );
            let before = facts.assume_proposition(claim(choice(&c)));
            let goal = claim(choice(&d));
            assert!(!before.contains_known(&goal), "{ty:?} -> {result:?}");
            let after = before.assume_condition(equal.clone(), true);
            assert!(after.contains_known(&goal), "{ty:?} -> {result:?}");
            assert_eq!(after.decide(&c), None);
        }
    }
}

#[test]
fn a_guarded_pointer_remains_an_input_through_a_datatype_call() {
    use crate::kernel::{
        IntegerComparisonOperator, Proposition, PureFactContext, PureFunctionSignature,
        StoredConditionTerm, reasoning::collect_proposition_connection_variables,
    };
    let _session = crate::kernel::VerificationSession::enter();
    let pointer = KernelType::Program(ProgramType::Int32.ptr());
    let data = KernelType::Algebraic(mix_type());
    let pack =
        PureFunctionSignature::new("pack".into(), vec![pointer.clone()], data.clone()).unwrap();
    let [p, q] = [987_831, 987_832].map(|id| KernelTerm::variable(pointer.clone(), Variable(id)));
    let [c, d] = [987_833, 987_834].map(|id| StoredConditionTerm::variable(Variable(id)));
    let argument = |guard: &StoredConditionTerm| {
        KernelTerm::written_conditional([guard.kernel_operand(), p.clone(), q.clone()]).unwrap()
    };
    // The signed 64-bit descriptor needs a written key for every slot.
    // A refusal at this boundary must leave the retained call usable.
    let signed = PureFunctionSignature::new(
        "signed".into(),
        vec![pointer],
        KernelType::Program(ProgramType::Int64),
    )
    .unwrap();
    let root = KernelTerm::call(&signed, vec![argument(&c)]).unwrap();
    assert!(
        crate::kernel::ExecutionValue::Shared(root.clone())
            .try_into_native()
            .is_err()
    );
    assert!(root.machine_call_identity().is_some());
    let equality = StoredConditionTerm::boolean_equal_raw(c.clone(), d.clone());
    for result in [KernelType::Integer, KernelType::Bool] {
        let observe =
            PureFunctionSignature::new("observe".into(), vec![data.clone()], result.clone())
                .unwrap();
        let claim = |guard: &StoredConditionTerm| {
            let choice = argument(guard);
            let value = KernelTerm::call(&pack, vec![choice]).unwrap();
            let value = KernelTerm::call(&observe, vec![value]).unwrap();
            let test = if result == KernelType::Integer {
                KernelTerm::integer_comparison(
                    IntegerComparisonOperator::Equal,
                    [value, KernelTerm::integer_literal(7.into())],
                )
                .unwrap()
            } else {
                value
            };
            Proposition::condition_is(StoredConditionTerm::from_root(test).unwrap(), true)
        };
        let premise = claim(&c);
        let mut inputs = std::collections::BTreeSet::new();
        collect_proposition_connection_variables(&premise, &mut inputs);
        assert_eq!(inputs, [987_831, 987_832, 987_833].map(Variable).into());
        let before = PureFactContext::new().assume_proposition(premise);
        let goal = claim(&d);
        assert!(!before.contains_known(&goal));
        let after = before.assume_condition(equality.clone(), true);
        assert!(after.contains_known(&goal));
        assert_eq!(after.decide(&c), None);
    }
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
