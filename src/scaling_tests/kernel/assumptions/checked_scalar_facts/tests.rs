use super::*;
use crate::kernel::test_terms as roots;
use crate::kernel::{
    IntegerTerm, KernelTerm, KernelType, MachineBinaryOp, SharedMachineIntegerTerm,
};

// Isolate this index: full PureFactContext admission still exports a native
// compatibility condition for consumers not migrated yet.
#[test]
fn shared_scalar_sources_keep_identity_and_branch_locality() {
    let mut previous = None;
    let mut query_work = None;
    for size in [8, 32, 96] {
        let mut root = KernelTerm::variable(
            KernelType::Program(MachineIntegerType::Int32.program_type()),
            Variable(991701),
        );
        for _ in 0..size {
            root = KernelTerm::machine_binary_shared(
                MachineIntegerType::Int32,
                MachineBinaryOp::Add,
                [root.clone(), root.clone()],
            );
        }
        let operand =
            SharedMachineIntegerTerm::from_shared(MachineIntegerType::Int32, root).unwrap();
        let observed = IntegerTerm::Machine(operand.clone());
        let source = crate::kernel::IntegerComparisonOperator::NotEqual.written(
            observed.clone().into(),
            IntegerTerm::constant(7.into()).into(),
        );
        let mut index = CheckedScalarFacts::default();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            index.adjust(&source, false);
            let (fact, truth) = index.literal_equality(operand.operand_view()).unwrap();
            assert_eq!((fact, *truth), (&source, false));
            assert_eq!(
                SignedConstantEvidence::exact_equality_value_view(
                    operand.operand_view(),
                    &Proposition::condition_is(fact.clone(), *truth)
                ),
                Some(7)
            );
        });
        assert!(!operand.has_boxed_operand());
        if let Some((old_size, old_work)) = previous {
            assert!(work <= old_work * size / old_size + 32);
        }
        previous = Some((size, work));
        let parent = index.clone();
        for value in 1..=size {
            let excluded = crate::kernel::IntegerComparisonOperator::Equal.written(
                observed.clone().into(),
                IntegerTerm::constant(value.into()).into(),
            );
            index.adjust(&excluded, false);
        }
        let (range, work) = crate::instrumentation::measure_deterministic_work(|| {
            index.past_exclusions(operand.operand_view(), 1, size as i64 + 1)
        });
        assert_eq!(range, (size as i64 + 1, size as i64 + 1));
        if let Some(expected) = query_work {
            assert_eq!(work, expected);
        }
        query_work = Some(work);
        assert_eq!(
            parent.past_exclusions(operand.operand_view(), 1, size as i64 + 1),
            (1, size as i64 + 1)
        );
        assert!(!operand.has_boxed_operand());
    }
}

#[test]
fn scalar_sources_preserve_truth_and_format() {
    let term = roots::int32_var(Variable(991702));
    let view = MachineOperandView::Shared(&term);
    let observed = IntegerTerm::Machine(roots::shared_machine(
        MachineIntegerType::Int32,
        term.clone(),
    ));
    let ordinary = crate::kernel::IntegerComparisonOperator::NotEqual
        .written(observed.into(), IntegerTerm::constant(7.into()).into());
    let mut index = CheckedScalarFacts::default();
    index.adjust(&ordinary, false);
    assert_eq!(
        index.literal_equality(view),
        Some(&(ordinary.clone(), false))
    );
    let wide = roots::root_condition::int64_equal(
        roots::int64_var(Variable(991702)),
        roots::int64_literal(7),
    );
    let mut index = CheckedScalarFacts::default();
    index.adjust(&wide, true);
    assert!(index.literals.is_empty());
}

#[test]
fn shared_scalar_premise_selection_keeps_written_truth() {
    let x = roots::int32_var(Variable(991703));
    let observed = IntegerTerm::Machine(roots::shared_machine(MachineIntegerType::Int32, x));
    let source = Proposition::condition_is(
        crate::kernel::IntegerComparisonOperator::NotEqual.written(
            observed.clone().into(),
            IntegerTerm::constant(7.into()).into(),
        ),
        false,
    );
    let goal = Proposition::condition_is(
        crate::kernel::IntegerComparisonOperator::Equal
            .written(observed.into(), IntegerTerm::constant(7.into()).into()),
        true,
    );
    let facts = PureFactContext::new().assume_proposition(source);
    let selected = facts.indexed_constant_equality_premises(&goal).unwrap();
    assert_eq!(selected.len(), 1);
    assert!(facts.contains_assumed_exact(&selected[0]));
    let selected_facts = PureFactContext::new().assume_proposition(selected[0].clone());
    assert!(PureFactContext::settles_exactly(&selected_facts, &goal));
    assert!(!PureFactContext::settles_exactly(
        &PureFactContext::new(),
        &goal
    ));
}

#[test]
fn promoted_call_endpoint_keys_preserve_typed_argument_identity() {
    use crate::kernel::{
        KernelTermExport, ProgramValue, PureFunctionArgument, VerificationSession,
    };
    let _session = VerificationSession::enter();
    use MachineIntegerType as T;
    let call = |source, argument, written| {
        let name = "promoted_digit";
        let declared = crate::kernel::DeclaredResultType::int32();
        let operand = if written {
            roots::written_mixed_call(source, name, vec![argument], declared)
        } else {
            roots::click_call(name, vec![argument], declared).with_machine_observation_type(source)
        };
        roots::machine_cast(source, T::Int32, operand)
    };
    let value = |bits| PureFunctionArgument::Value(ProgramValue::uint64_literal(bits));
    let shared = || {
        PureFunctionArgument::SharedMachine(roots::shared_machine(
            T::UInt64,
            roots::uint64_literal(7),
        ))
    };
    let native = call(T::UInt8, value(7), true);
    let retained = call(T::UInt8, shared(), true);
    let root = call(T::UInt8, shared(), false);
    let exports = KernelTermExport::machine_export_count();
    let key = |term: &KernelTerm| ScalarOperandKey::new(MachineOperandView::Shared(term));
    assert_eq!(key(&native), key(&retained));
    assert_eq!(key(&native), key(&root));
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    let different = call(T::UInt8, value(8), true);
    assert_ne!(key(&native), key(&different));
    let signed = PureFunctionArgument::Value(roots::int64_value(roots::int64_literal(7)));
    let different_sort = call(T::UInt8, signed, true);
    assert_ne!(key(&native), key(&different_sort));
    let different_cast = call(T::Int8, value(7), true);
    assert_ne!(key(&native), key(&different_cast));
}

#[test]
fn arithmetic_call_endpoint_keys_preserve_argument_identity_and_opaque_refusal() {
    use crate::kernel::{
        KernelTermExport, ProgramValue, PureFunctionArgument, VerificationSession,
    };
    let _session = VerificationSession::enter();
    use MachineIntegerType as T;
    let argument = |shared: bool| {
        if shared {
            PureFunctionArgument::SharedMachine(roots::shared_machine(
                T::UInt64,
                roots::uint64_literal(7),
            ))
        } else {
            PureFunctionArgument::Value(ProgramValue::uint64_literal(7))
        }
    };
    let name = "arithmetic_digit";
    let call = |shared, written, format| {
        let args = vec![argument(shared)];
        let declared = crate::kernel::DeclaredResultType::int32();
        if written {
            roots::written_mixed_call(format, name, args, declared)
        } else {
            roots::click_call(name, args, declared).with_machine_observation_type(format)
        }
    };
    let key = |term: &KernelTerm| ScalarOperandKey::new(MachineOperandView::Shared(term));
    let exports = KernelTermExport::machine_export_count();
    for invert in [false, true] {
        let expression = |shared, written| {
            let operand = roots::machine_cast(T::UInt8, T::Int32, call(shared, written, T::UInt8));
            if invert {
                KernelTerm::machine_unary_shared(
                    T::Int32,
                    crate::kernel::MachineUnaryOp::BitwiseNot,
                    operand,
                )
            } else {
                roots::int32_add(operand, roots::int32_literal(1))
            }
        };
        let native = expression(false, true);
        let retained = expression(true, true);
        assert_eq!(key(&native), key(&retained));
        assert_eq!(key(&native), key(&expression(true, false)));
    }
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    let read = roots::read_root(
        T::Int32,
        ProgramPoint::at(&crate::kernel::intern_memory_ref(&SymbolicMemory::new())),
        Address::null(),
        LoadKind::Int32,
    );
    let operands = [call(false, true, T::Int32), read.clone()]
        .map(crate::kernel::primitives::StoredBinaryOperand::new);
    let mixed = KernelTerm::from_stored_binary(
        T::Int32,
        T::Int32,
        MachineBinaryOp::Add,
        operands.each_ref(),
    );
    let retained = roots::int32_add(call(true, false, T::Int32), read.clone());
    for root in [&mixed, &retained] {
        let expression = MachineOperandView::Shared(root);
        assert!(!selected_call_expression(expression));
        let (format, operator, [left, right]) = expression.binary().expect("sum");
        assert_eq!(format, T::Int32);
        assert_eq!(operator, MachineBinaryOp::Add);
        assert!(left.is_click_function_call());
        assert!(!right.is_click_function_call());
        assert_eq!(right.read_kind(), Some(LoadKind::Int32));
        assert!(root.has_machine_reads());
    }
    assert_eq!(key(&mixed), key(&retained));
    assert_ne!(
        key(&mixed),
        key(&roots::int32_add(
            call(false, true, T::Int32),
            roots::int32_literal(0)
        ))
    );
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    assert!(!read.has_cached_native_argument());
    assert_ne!(
        key(&roots::int32_add(
            call(false, true, T::Int32),
            roots::int32_literal(1)
        )),
        key(&roots::int32_add(
            call(true, true, T::Int32),
            roots::int32_literal(2)
        ))
    );
}

#[test]
fn opaque_call_endpoint_observation_is_linear_cold_and_constant_warm() {
    use crate::kernel::{KernelTermExport, PureFunctionArgument};
    let mut samples = Vec::new();
    for depth in [8, 32, 96] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut root = roots::click_call(
            "shared_endpoint_leaf",
            vec![PureFunctionArgument::Value(roots::int32_literal_value(7))],
            crate::kernel::DeclaredResultType::int32(),
        );
        for _ in 0..depth {
            root = KernelTerm::machine_binary_shared(
                MachineIntegerType::Int32,
                MachineBinaryOp::Add,
                [root.clone(), root],
            );
        }
        let exports = KernelTermExport::machine_export_count();
        let (key, cold) = crate::instrumentation::measure_deterministic_work(|| {
            ScalarOperandKey::new(MachineOperandView::Shared(&root))
        });
        let (_, warm) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..8 {
                assert_eq!(
                    ScalarOperandKey::new(MachineOperandView::Shared(&root)),
                    key
                );
            }
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push((depth, cold, warm));
    }
    for pair in samples.windows(2) {
        let [
            (small, cold_small, warm_small),
            (large, cold_large, warm_large),
        ] = pair
        else {
            unreachable!()
        };
        assert!(cold_large * small <= cold_small * large * 2, "{samples:?}");
        assert!(*warm_large <= warm_small + 8, "{samples:?}");
    }
}
