use super::*;
use crate::kernel::VerificationSession;
use crate::kernel::machine_integer::FORMATS_THROUGH_64 as FORMATS;
fn call(format: MachineIntegerType, name: &str) -> KernelTerm {
    let application = SharedPureApplication::intern_declared(
        name.into(),
        vec![PureFunctionArgument::from(
            crate::kernel::test_terms::int32_variable_value(995810),
        )],
        crate::kernel::DeclaredResultType::int32(),
    );
    KernelTermImport::default().machine_call(format, &application)
}

// A call has no literal folding. Only the 32/64-bit conversions and
// the two readings of the same 64 bits have special spellings.
fn converted_call(
    source: MachineIntegerType,
    target: MachineIntegerType,
    root: &KernelTerm,
) -> KernelTerm {
    use crate::kernel::MachineCastSpelling as S;
    use MachineIntegerType::*;
    let spelling = match (source, target) {
        (a, b) if a == b => return root.clone(),
        (UInt64, Int64) => return root.with_machine_observation_type(Int64),
        (Int64, UInt64) => S::UInt64FromInt64,
        (Int32, Int64) => S::Int64From32,
        (UInt32, Int64) => S::Int64FromUInt32,
        (Int32, UInt64) => S::UInt64FromInt32,
        (UInt32, UInt64) => S::UInt64From32,
        (Int64 | UInt64, Int32 | UInt32) => S::UInt32From64,
        _ => return roots::machine_cast(source, target, root.clone()),
    };
    roots::legacy_cast(spelling, root.clone()).with_machine_observation_type(target)
}

fn call_domain(
    format: MachineIntegerType,
    op: MachineBinaryOp,
    left: &KernelTerm,
    right: &KernelTerm,
    defined: bool,
) -> Vec<ProofObligation> {
    use MachineBinaryOp::*;
    let signed = format.is_signed();
    let domain = if matches!(op, Divide | Remainder) {
        let differs = |operand: &KernelTerm, bits| {
            Proposition::condition_is(
                crate::kernel::machine_integer::comparison::condition_for_operand_views(
                    format,
                    CompareRelation::Equal,
                    [
                        operand.into(),
                        (&roots::machine_literal(format, bits)).into(),
                    ],
                ),
                false,
            )
        };
        let nonzero = defined.then(|| differs(right, 0));
        // A literal numerator of one cannot overflow on division by -1.
        let representable = (signed && left != &roots::int32_literal(1)).then(|| {
            Proposition::Or(
                Box::new(differs(left, 1u128 << (format.bits() - 1))),
                Box::new(differs(right, format.mask())),
            )
        });
        match (nonzero, representable) {
            (Some(a), Some(b)) => Proposition::And(Box::new(a), Box::new(b)),
            (Some(only), None) | (None, Some(only)) => only,
            (None, None) => return vec![],
        }
    } else if signed {
        let [a, b] =
            [left, right].map(|root| roots::integer_observation(format, root.clone()).unwrap());
        let exact = match op {
            Add => IntegerTerm::add(a, b),
            Subtract => IntegerTerm::subtract(a, b),
            Multiply => IntegerTerm::multiply(a, b),
            _ => unreachable!(),
        };
        Proposition::arithmetic_result_range(format, exact)
    } else {
        return vec![];
    };
    vec![
        ProofObligation::evaluation_domain(domain).with_context("arithmetic expression is defined"),
    ]
}

#[test]
fn common_call_observations_retain_roots_and_cast_spellings() {
    let _session = VerificationSession::enter();
    for source in FORMATS {
        let root = call(source, "observed_call");
        let exports = KernelTermExport::machine_export_count();
        let IntegerTerm::Machine(observed) =
            MachineOperandView::Shared(&root).observe(source).unwrap()
        else {
            panic!()
        };
        assert_eq!(observed.shared_operand(), Some(&root));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        for destination in FORMATS
            .into_iter()
            .chain([MachineIntegerType::Int128, MachineIntegerType::UInt128])
        {
            let expected = converted_call(source, destination, &root);
            for count in [1, 3] {
                let exports = KernelTermExport::machine_export_count();
                let (path, _) = super::super::super::identity_cast_tests::cast_chain(
                    &root,
                    destination.program_type(),
                    count,
                );
                assert!(path.facts.is_empty() && path.obligations.is_empty());
                assert_eq!(
                    path.value.shared(),
                    Some(&expected),
                    "{source:?} to {destination:?}"
                );
                assert_eq!(KernelTermExport::machine_export_count(), exports);
            }
        }
    }
}

/// A call observed as an operand and the same call observed on its own are
/// one Integer term: `defined(f(x) - 1)`'s bounds then name the
/// `to_integer(f(x))` that a goal spells.
#[test]
fn a_call_operand_observation_is_the_call_observed_alone() {
    let _session = VerificationSession::enter();
    for format in FORMATS {
        let root = call(format, "observed_operand_call");
        let IntegerTerm::Machine(operand) =
            MachineOperandView::Shared(&root).observe(format).unwrap()
        else {
            panic!("a call operand is a machine observation")
        };
        let alone = SharedMachineIntegerTerm::observe_call_root(format, root.clone()).unwrap();
        assert_eq!(operand.id(), alone.id(), "{format:?}");
        assert_eq!(operand.shared_operand(), Some(&root), "{format:?}");
    }
}

#[test]
fn common_call_arithmetic_preserves_promotions_and_domains() {
    let _session = VerificationSession::enter();
    for a in FORMATS {
        for b in FORMATS {
            let l = call(a, "left_call");
            let r = call(b, "right_call");
            // In LP64 all narrow arguments promote to int. A signed
            // long covers every unsigned int.
            use MachineIntegerType::{Int32, Int64, UInt32, UInt64};
            let format = match (a, b) {
                (UInt64, _) | (_, UInt64) => UInt64,
                (Int64, _) | (_, Int64) => Int64,
                (UInt32, _) | (_, UInt32) => UInt32,
                _ => Int32,
            };
            let left = converted_call(a, format, &l);
            let right = converted_call(b, format, &r);
            for op in [
                MachineBinaryOp::Add,
                MachineBinaryOp::Subtract,
                MachineBinaryOp::Multiply,
                MachineBinaryOp::Divide,
                MachineBinaryOp::Remainder,
            ] {
                for defined in [false, true] {
                    let mut execution = ExecutionBudget::new();
                    let mut budget = SpecEvaluation::logical(&mut execution);
                    budget.program_definedness = defined;
                    let expected = roots::binary(format, op, left.clone(), right.clone());
                    let debts = call_domain(format, op, &left, &right, defined);
                    let exports = KernelTermExport::machine_export_count();
                    let actual =
                        apply_values(Some(op), &l.clone().into(), &r.clone().into(), &budget)
                            .unwrap();
                    assert_eq!(KernelTermExport::machine_export_count(), exports);
                    assert_eq!(actual.value, expected, "{a:?} {b:?} {op:?}");
                    assert_eq!(
                        actual.obligations, debts,
                        "{a:?} {b:?} {op:?} defined{defined}"
                    );
                }
            }
        }
    }
}

#[test]
fn common_call_root_readings_keep_wide_refusals_and_borrow_arguments() {
    let _session = VerificationSession::enter();
    for format in FORMATS
        .into_iter()
        .chain([MachineIntegerType::Int128, MachineIntegerType::UInt128])
    {
        let root = call(format, "borrowed_call");
        let exports = KernelTermExport::machine_export_count();
        assert_eq!(
            root.declared_result(),
            &crate::kernel::DeclaredResultType::int32()
        );
        assert_eq!(root.children(), &[roots::int32_variable(995810)]);
        let KernelTermNode::Call { name, arguments } = root.node() else {
            panic!("a machine call")
        };
        assert_eq!(name, "borrowed_call");
        let identity = root.machine_call_identity().unwrap();
        let selected = KernelTermExport::default()
            .machine_call_arguments(arguments)
            .unwrap();
        let [PureFunctionArgument::SharedMachine(crate::kernel::MachineCallArgument(arg))] =
            selected.as_slice()
        else {
            panic!("retained machine argument")
        };
        assert_eq!(arg.shared_operand(), Some(&roots::int32_variable(995810)));
        assert!(std::sync::Arc::ptr_eq(
            &identity,
            &root.machine_call_identity().unwrap()
        ));
        assert!(!root.has_exported_machine_leaf());
        assert_eq!(MachineOperandView::Shared(&root).root_width(), None);
        assert_eq!(
            MachineOperandView::Shared(&root).accepts_cast_operand(format),
            format.bits() != 128
        );
        assert_eq!(
            MachineOperandView::Shared(&root).observe(format).is_some(),
            format.bits() != 128
        );
        if format.bits() == 128 {
            assert!(cast(&root.clone().into(), ProgramType::Int32).is_none());
            let mut execution = ExecutionBudget::new();
            let budget = SpecEvaluation::logical(&mut execution);
            assert!(
                apply_values(
                    Some(MachineBinaryOp::Divide),
                    &root.clone().into(),
                    &root.clone().into(),
                    &budget
                )
                .is_none()
            );
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

mod scaling_tests {
    include!("../../../scaling_tests/kernel/spec/shared_machine_calls.rs");
}

#[test]
fn wide_call_identity_casts_keep_the_native_type_refusal() {
    let _session = VerificationSession::enter();
    for source in [MachineIntegerType::Int128, MachineIntegerType::UInt128] {
        for target in [
            ProgramType::Int128,
            ProgramType::UInt128,
            ProgramType::Int32,
        ] {
            for count in [1, 3] {
                let root = call(source, "wide_call");
                let native = SpecValue::Shared(root.clone()).into_native();
                let state = ExecutionState::new();
                let mut values: crate::persistent::PersistentMap<
                    crate::kernel::BindingName,
                    crate::kernel::KernelTerm,
                > = crate::persistent::PersistentMap::default();
                values.insert("x".into(), root);
                for shared in [false, true] {
                    let mut expression = if shared {
                        SpecExpression::ProgramExpression(ProgramExpression::Variable("x".into()))
                    } else {
                        SpecExpression::value(native.clone())
                    };
                    for _ in 0..count {
                        expression = SpecExpression::Cast(Box::new(expression), target);
                    }
                    let scope = SpecScope {
                        values: Some(&values),
                        ..SpecScope::unbound(&state, None)
                    };
                    let mut execution = ExecutionBudget::new();
                    let mut budget = SpecEvaluation::logical(&mut execution);
                    let exports = KernelTermExport::machine_export_count();
                    let paths = evaluate_spec_expression_paths_with_algebraic_bindings_in(
                        scope,
                        &expression,
                        &PureFactContext::new(),
                        &mut budget,
                    )
                    .unwrap();
                    assert!(paths.is_empty());
                    assert_eq!(
                        budget.dropped_runtime_error,
                        Some(RuntimeError::TypeMismatch)
                    );
                    if shared {
                        assert_eq!(KernelTermExport::machine_export_count(), exports);
                    }
                }
            }
        }
    }
}

fn call_expression(format: MachineIntegerType, arguments: Vec<SpecExpression>) -> SpecExpression {
    SpecExpression::PureFunctionApplication {
        call: crate::kernel::SpecPureCall::fixture_with_local(
            "produced_call".into(),
            crate::kernel::KernelType::Program(format.program_type()),
            arguments
                .into_iter()
                .map(SpecPureFunctionArgument::Value)
                .collect(),
            format.program_type(),
        ),
        pointer_result: None,
        result_object_class: None,
    }
}

fn produced_paths(expression: &SpecExpression, legacy: bool) -> Vec<SpecExpressionPath> {
    produced_paths_at(&ExecutionState::new(), expression, legacy)
}

/// [`produced_paths`] at `state`, so that two evaluations read at one point.
fn produced_paths_at(
    state: &ExecutionState,
    expression: &SpecExpression,
    legacy: bool,
) -> Vec<SpecExpressionPath> {
    let mut execution = ExecutionBudget::new();
    let mut budget = SpecEvaluation::logical(&mut execution);
    budget.machine_preparation_disabled = legacy;
    budget.machine_result_production_disabled = legacy;
    evaluate_spec_expression_paths_with_algebraic_bindings_in(
        SpecScope::unbound(state, None),
        expression,
        &PureFactContext::new(),
        &mut budget,
    )
    .unwrap()
}

#[test]
fn actual_call_producers_keep_all_integer_types_and_nested_arguments() {
    let _session = VerificationSession::enter();
    let input = SpecExpression::value(crate::kernel::test_terms::int32_variable_value(995830));
    for format in FORMATS
        .into_iter()
        .chain([MachineIntegerType::Int128, MachineIntegerType::UInt128])
    {
        for (argument, expected_argument) in [
            input.clone(),
            call_expression(MachineIntegerType::Int32, vec![input.clone()]),
        ]
        .into_iter()
        .zip([
            roots::int32_variable(995830),
            KernelTerm::fixture_call(
                KernelType::Program(ProgramType::Int32),
                "produced_call".into(),
                vec![roots::int32_variable(995830)],
            ),
        ]) {
            let expression = call_expression(format, vec![argument]);
            let exports = KernelTermExport::machine_export_count();
            let paths = produced_paths(&expression, false);
            assert_eq!(paths.len(), 1);
            let SpecValue::Shared(root) = &paths[0].value else {
                panic!("common call result")
            };
            assert_eq!(root.ty(), &KernelType::Program(format.program_type()));
            assert!(matches!(root.node(), KernelTermNode::Call { .. }));
            assert!(paths[0].facts.is_empty());
            assert!(paths[0].obligations.is_empty());
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            let expected = KernelTerm::fixture_call(
                KernelType::Program(format.program_type()),
                "produced_call".into(),
                vec![expected_argument],
            );
            assert_eq!(root, &expected, "{format:?}");
            assert_eq!(root.declared_result(), expected.declared_result());
        }
    }
}

fn check_call_argument(value: ProgramValue, expected: &KernelTerm) {
    let format = MachineIntegerType::from_program_type(value.program_type()).unwrap();
    let stored = crate::kernel::StoredProgramValue::from(value.clone());
    let exports = KernelTermExport::machine_export_count();
    let argument = SpecCallArgument::from_value(SpecValue::Native(value));
    let (root, carrier) = argument.clone().into_typed_call_operand();
    assert_eq!(&root, expected);
    assert_eq!(carrier.unwrap().producer(), expected);
    assert_eq!(
        SpecCallArgument::call_operands(vec![argument.clone()]),
        std::slice::from_ref(expected)
    );
    let payload = call_arguments(vec![argument]).pop().unwrap();
    let explicit = KernelTermExport::default().argument(expected).unwrap();
    for slot in [payload, stored.pure_call_argument(), explicit] {
        let PureFunctionArgument::SharedMachine(crate::kernel::MachineCallArgument(word)) = &slot
        else {
            panic!("expected a shared {format:?} argument");
        };
        assert_eq!(word.ty(), format);
        assert_eq!(word.producer(), expected);
        assert_eq!(
            slot.machine_identity(),
            SharedMachineIntegerTerm::observe_shared(format, expected.clone())
        );
    }
    assert!(!expected.has_cached_machine_leaf());
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

#[test]
fn spec_integer_arguments_keep_signedness_and_argument_order_in_both_call_paths() {
    let _session = VerificationSession::enter();
    let mut arguments = Vec::new();
    let mut expected = Vec::new();
    for (i, format) in FORMATS
        .into_iter()
        .chain([MachineIntegerType::Int128, MachineIntegerType::UInt128])
        .enumerate()
    {
        let name = Variable(995860 + i as u64);
        let root = roots::machine_variable(format, name);
        let value = format.symbolic_value(name);
        check_call_argument(value.clone(), &root);
        arguments.push(SpecExpression::value(value));
        expected.push(root);
    }
    let expression = call_expression(MachineIntegerType::Int32, arguments);
    let exports = KernelTermExport::machine_export_count();
    for disabled in [false, true] {
        let paths = produced_paths(&expression, disabled);
        let [path] = paths.as_slice() else {
            panic!("one call path")
        };
        let (format, call) = path.value.machine().unwrap();
        assert_eq!(format, MachineIntegerType::Int32);
        assert_eq!(call.children(), expected.as_slice());
        assert!(path.facts.is_empty() && path.obligations.is_empty());
    }
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

#[test]
fn word64_arguments_keep_written_literal_keys_and_selected_read_sites() {
    use crate::kernel::execution_value::storage_keys::{ArgumentKey, ProgramStorageKey};
    let _session = VerificationSession::enter();
    let point = ExecutionState::new()
        .begin_function_entry_memory()
        .program_point();
    let cell = Address::symbolic(Variable(995880));
    for format in [MachineIntegerType::Int64, MachineIntegerType::UInt64] {
        let mut keys = Vec::new();
        for root in [
            roots::uint32_literal(7).with_machine_observation_type(format),
            roots::machine_literal(format, 7),
            roots::read_root(
                format,
                point.clone().for_exact_read(),
                cell.clone(),
                LoadKind::Bits64,
            ),
            roots::read_root(
                format,
                point.clone().for_indexed_cell_read(),
                cell.clone(),
                LoadKind::Bits64,
            ),
        ] {
            let value = roots::machine_value(format, root.clone());
            check_call_argument(value.clone(), &root);
            let expected = ArgumentKey::Program(ProgramStorageKey::native(&value));
            let argument = SpecCallArgument::from_value(SpecValue::Native(value));
            let payload = call_arguments(vec![argument]);
            let key = ArgumentKey::native(&payload[0]);
            assert_eq!(key, expected);
            keys.push(key);
        }
        assert_ne!(keys[0], keys[1], "different written literal widths");
        assert_eq!(keys[2], keys[3], "same selected cell and version");
    }
}

#[test]
fn word64_mixed_spec_arguments_keep_exact_keys_through_selected_slots() {
    use crate::kernel::execution_value::storage_keys::ArgumentKey;
    use std::hash::{DefaultHasher, Hash, Hasher};
    let _session = VerificationSession::enter();
    let fingerprint = |value: &ProgramValue| {
        let mut hash = DefaultHasher::new();
        value.hash(&mut hash);
        hash.finish()
    };
    for format in [MachineIntegerType::Int64, MachineIntegerType::UInt64] {
        let make = |bits| {
            ProgramValue::machine_call(
                format,
                "selected_wide_input".into(),
                vec![
                    PureFunctionArgument::from(roots::int32_literal_value(bits)),
                    PureFunctionArgument::Integer(IntegerTerm::constant_i64(37).into()),
                    PureFunctionArgument::from(roots::machine_literal_value(
                        MachineIntegerType::UInt64,
                        9,
                    )),
                ],
            )
            .unwrap()
        };
        let selected = make(11);
        let other = make(12);
        let (_, root) = selected.written_integer_root().unwrap();
        let call = root.node().written_word_mixed_call().unwrap();
        assert!(!call.has_native_output());
        let exports = KernelTermExport::machine_export_count();
        check_call_argument(selected.clone(), root);
        let argument = SpecCallArgument::from_value(SpecValue::Native(selected.clone()));
        let payload = call_arguments(vec![argument]).pop().unwrap();
        let expected = PureFunctionArgument::from(selected.clone());
        assert_eq!(
            ArgumentKey::native(&payload),
            ArgumentKey::native(&expected)
        );
        let imported = KernelTermImport::default().argument(&payload);
        assert_eq!(imported.id(), root.id());
        assert!(!call.has_native_output());
        assert_eq!(
            KernelTermExport::default().argument(&imported).unwrap(),
            payload
        );
        let output = KernelTermExport::machine_program_value(format, &imported).unwrap();
        assert_eq!(output, selected);
        assert_eq!(fingerprint(&output), fingerprint(&selected));
        assert_ne!(selected, other);
        assert_eq!(output.cmp(&other), selected.cmp(&other));
        assert!(!call.has_native_output());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[test]
fn word64_mixed_spec_arguments_keep_nested_signed_and_unsigned_keys() {
    use crate::kernel::execution_value::storage_keys::ArgumentKey;
    use std::hash::{DefaultHasher, Hash, Hasher};

    let _session = VerificationSession::enter();
    let exports = KernelTermExport::machine_export_count();
    let formats = [MachineIntegerType::Int64, MachineIntegerType::UInt64];
    for outer in formats {
        let mut keys = Vec::new();
        for inner in formats {
            let input = ProgramValue::machine_call(
                inner,
                "nested_input".into(),
                vec![PureFunctionArgument::from(roots::int32_literal_value(17))],
            )
            .unwrap();
            let (_, input_root) = input.written_integer_root().unwrap();
            let inner_call = input_root.node().written_word_mixed_call().unwrap();
            let value = ProgramValue::machine_call(
                outer,
                "nested_result".into(),
                vec![
                    PureFunctionArgument::Integer(IntegerTerm::constant_i64(3).into()),
                    PureFunctionArgument::from(input.clone()),
                ],
            )
            .unwrap();
            let (_, root) = value.written_integer_root().unwrap();
            let outer_call = root.node().written_word_mixed_call().unwrap();
            check_call_argument(value.clone(), root);
            let argument = StoredProgramValue::from(value.clone()).pure_call_argument();
            let expected = PureFunctionArgument::from(value.clone());
            assert_eq!(argument, expected);
            let hash = |arg: &PureFunctionArgument| {
                let mut state = DefaultHasher::new();
                arg.hash(&mut state);
                state.finish()
            };
            assert_eq!(hash(&argument), hash(&expected));
            keys.push(ArgumentKey::native(&argument));
            let projected = KernelTermImport::default().argument(&argument);
            assert_eq!(projected.id(), root.id());
            assert_eq!(
                KernelTermExport::default().argument(&projected).unwrap(),
                argument
            );
            let output = KernelTermExport::machine_program_value(outer, &projected).unwrap();
            assert_eq!(output, value);
            assert!(!inner_call.has_native_output());
            assert!(!outer_call.has_native_output());
        }
        assert_ne!(keys[0], keys[1], "nested carrier signedness");
    }
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

#[test]
fn word64_mixed_spec_arguments_check_the_selected_key_before_dropping_a_descriptor() {
    let _session = VerificationSession::enter();
    let format = MachineIntegerType::Int64;
    let direct = call(format, "direct_keyed_argument");
    let value = ProgramValue::from_wide_call_result(&direct).unwrap();
    let exports = KernelTermExport::machine_export_count();
    let arg = SpecCallArgument::from_value(SpecValue::Native(value.clone()));
    let payload = call_arguments(vec![arg]).pop().unwrap();
    let PureFunctionArgument::SharedMachine(crate::kernel::MachineCallArgument(selected)) =
        &payload
    else {
        panic!("selected direct call");
    };
    assert_eq!(selected.producer().id(), direct.id());
    assert_eq!(
        KernelTermExport::default()
            .argument(selected.producer())
            .unwrap(),
        payload
    );
    let output = KernelTermExport::machine_program_value(format, selected.producer()).unwrap();
    assert_eq!(output, value);
    assert!(!selected.has_boxed_operand());

    // A selected load has no arithmetic leaf spelling. Its own read
    // descriptor is sufficient to reconstruct the exact argument key.
    let point = ExecutionState::new()
        .begin_function_entry_memory()
        .program_point();
    let read = roots::read_root(
        MachineIntegerType::Int32,
        point.for_exact_read(),
        Address::symbolic(Variable(1_099_393)),
        LoadKind::Int32,
    );
    let selected = ProgramValue::machine_call(
        format,
        "read_keyed_argument".into(),
        vec![PureFunctionArgument::from(roots::machine_value(
            MachineIntegerType::Int32,
            read.clone(),
        ))],
    )
    .unwrap();
    let (_, root) = selected.written_integer_root().unwrap();
    check_call_argument(selected.clone(), root);
    let arg = SpecCallArgument::from_value(SpecValue::Native(selected.clone()));
    let payload = call_arguments(vec![arg]).pop().unwrap();
    assert_eq!(payload, PureFunctionArgument::from(selected.clone()));
    let imported = KernelTermImport::default().argument(&payload);
    assert_eq!(imported.id(), root.id());
    assert_eq!(
        KernelTermExport::default().argument(&imported).unwrap(),
        payload
    );
    let output = KernelTermExport::machine_program_value(format, &imported).unwrap();
    assert_eq!(output, selected);
    assert!(
        !root
            .node()
            .written_word_mixed_call()
            .unwrap()
            .has_native_output()
    );
    assert!(!read.has_exported_machine_leaf());
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

#[test]
fn word64_spec_arguments_preserve_address_metadata_and_complete_word_refusals() {
    use crate::kernel::effective_type::{CAccessClass, CScalarClass};
    let _session = VerificationSession::enter();
    let address = Address::symbolic(Variable(995881));
    let exports = KernelTermExport::machine_export_count();
    for format in [MachineIntegerType::Int64, MachineIntegerType::UInt64] {
        for class in [CScalarClass::Int, CScalarClass::Char] {
            let root = KernelTerm::rewritten_integer_address(
                format,
                &address,
                Some(CAccessClass::Scalar(class)),
            );
            let numeric = roots::machine_value(format, root.clone());
            check_call_argument(numeric.clone(), &root);
            let descriptor = PureFunctionArgument::from(numeric.clone());
            for input in [SpecValue::Native(numeric), SpecValue::Shared(root.clone())] {
                let argument = SpecCallArgument::from_value(input);
                let (operand, selected) = argument.clone().into_typed_call_operand();
                assert_eq!(operand, root);
                assert_eq!(selected.unwrap().producer().id(), root.id());
                let payload = call_arguments(vec![argument]).pop().unwrap();
                let PureFunctionArgument::SharedMachine(crate::kernel::MachineCallArgument(word)) =
                    &payload
                else {
                    panic!("projected address argument")
                };
                assert_eq!(payload, descriptor);
                assert_eq!(payload.machine_identity(), descriptor.machine_identity());
                let imported = KernelTermImport::default().argument(&payload);
                assert_eq!(imported.id(), root.id());
                let KernelTermNode::IntegerAddress { object_class, .. } = imported.node() else {
                    panic!("selected address")
                };
                assert_eq!(object_class.as_ref(), Some(&CAccessClass::Scalar(class)));
                assert!(!word.has_boxed_operand());
                assert!(!root.has_cached_native_argument());
            }
        }
        let complete = roots::machine_literal_value(format, 7).complete_word(address.clone());
        let payload = call_arguments(vec![SpecCallArgument::from_value(SpecValue::Native(
            complete.clone(),
        ))]);
        assert!(
            matches!(&payload[0], crate::kernel::program_argument!(value) if value == &complete)
        );
        assert!(
            ProgramValue::machine_call(format, "reject_pointer_word".into(), payload).is_none()
        );
    }
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

#[test]
fn full_width_arguments_keep_high_bits_and_written_call_refusals() {
    let _session = VerificationSession::enter();
    for format in [MachineIntegerType::Int128, MachineIntegerType::UInt128] {
        let bits = (1u128 << 127) | 23;
        let literal = roots::machine_literal_value(format, bits);
        check_call_argument(literal.clone(), &roots::machine_literal(format, bits));

        let expression = call_expression(format, vec![SpecExpression::value(literal)]);
        for disabled in [false, true] {
            let paths = produced_paths(&expression, disabled);
            let [path] = paths.as_slice() else {
                panic!("one wide result")
            };
            let (_, root) = path.value.machine().unwrap();
            assert!(call_cast_refused(&path.value, format.program_type()));
            let argument = SpecCallArgument::from_value(path.value.clone());
            let payload = call_arguments(vec![argument]);
            let [PureFunctionArgument::SharedMachine(crate::kernel::MachineCallArgument(word))] =
                payload.as_slice()
            else {
                panic!("shared wide call argument")
            };
            assert_eq!(word.ty(), format);
            assert_eq!(word.producer(), root);
            assert!(call_cast_refused(
                &SpecValue::Shared(word.producer().clone()),
                ProgramType::Int32
            ));
        }
    }
}

#[test]
fn spec_call_arguments_keep_registered_names_selected_reads_and_nested_calls_distinct() {
    let _session = VerificationSession::enter();
    let format = MachineIntegerType::Int32;
    let read = roots::read_root(
        format,
        ExecutionState::new()
            .begin_function_entry_memory()
            .program_point(),
        Address::symbolic(Variable(995870)),
        LoadKind::Int32,
    );
    let (name, selected) = roots::name_integer_read(&read);
    let named = roots::int32_var(name);
    assert_ne!(named, selected);
    for root in [named, selected] {
        check_call_argument(roots::int32_value(root.clone()), &root);
        let nested = KernelTerm::fixture_call(
            KernelType::Program(ProgramType::Int32),
            "inner".into(),
            vec![root],
        );
        check_call_argument(roots::int32_value(nested.clone()), &nested);
    }
}

#[test]
fn actual_call_results_keep_deferred_bindings_and_wide_cast_refusals() {
    let _session = VerificationSession::enter();
    for format in FORMATS
        .into_iter()
        .chain([MachineIntegerType::Int128, MachineIntegerType::UInt128])
    {
        let call = call_expression(format, vec![]);
        let bound = SpecExpression::Let {
            name: "result".into(),
            value: Box::new(call.clone()),
            body: Box::new(SpecExpression::ProgramExpression(
                ProgramExpression::Variable("result".into()),
            )),
        };
        let exports = KernelTermExport::machine_export_count();
        assert_eq!(produced_paths(&bound, false), produced_paths(&call, false));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        if format.bits() == 128 {
            for target in [
                ProgramType::Int128,
                ProgramType::UInt128,
                ProgramType::Int32,
            ] {
                let cast = SpecExpression::Cast(Box::new(call.clone()), target);
                for legacy in [false, true] {
                    let mut execution = ExecutionBudget::new();
                    let mut budget = SpecEvaluation::logical(&mut execution);
                    budget.machine_result_production_disabled = legacy;
                    let paths = evaluate_spec_expression_paths_with_algebraic_bindings_in(
                        SpecScope::unbound(&ExecutionState::new(), None),
                        &cast,
                        &PureFactContext::new(),
                        &mut budget,
                    )
                    .unwrap();
                    assert!(paths.is_empty());
                    assert_eq!(
                        budget.dropped_runtime_error,
                        Some(RuntimeError::TypeMismatch)
                    );
                }
            }
        }
    }
}

#[test]
fn actual_call_native_handoff_retains_nested_call_arguments() {
    let _session = VerificationSession::enter();
    let expression = call_expression(
        MachineIntegerType::Int32,
        vec![call_expression(MachineIntegerType::Int32, vec![])],
    );
    let mut paths = produced_paths(&expression, false);
    let SpecValue::Shared(root) = &paths[0].value else {
        panic!()
    };
    let root = root.clone();
    let child = root.children()[0].clone();
    let exports = KernelTermExport::machine_export_count();
    let native = paths.pop().unwrap().value.into_native();
    let ProgramValue::Int32(word) = native else {
        panic!("retained signed call result");
    };
    assert_eq!(word.operand_root().id(), root.id());
    assert_eq!(word.operand_root().children()[0].id(), child.id());
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

#[test]
fn actual_call_arithmetic_keeps_results_and_definedness() {
    let _session = VerificationSession::enter();
    let call = call_expression(MachineIntegerType::Int32, vec![]);
    let one = SpecExpression::value(crate::kernel::test_terms::int32_literal_value(1));
    let format = MachineIntegerType::Int32;
    let produced = |args| {
        KernelTerm::fixture_call(
            KernelType::Program(ProgramType::Int32),
            "produced_call".into(),
            args,
        )
    };
    let root = produced(vec![]);
    let unit = roots::int32_literal(1);
    let sum = roots::binary(format, MachineBinaryOp::Add, root.clone(), unit.clone());
    let quotient = roots::binary(format, MachineBinaryOp::Divide, unit.clone(), root.clone());
    let addition = SpecExpression::Add(Box::new(call.clone()), Box::new(one.clone()));
    for defined in [false, true] {
        let add_debt = call_domain(format, MachineBinaryOp::Add, &root, &unit, defined);
        let division_debt = call_domain(format, MachineBinaryOp::Divide, &unit, &root, defined);
        for (expression, expected, debts) in [
            (addition.clone(), sum.clone(), add_debt.clone()),
            (
                SpecExpression::Divide(Box::new(one.clone()), Box::new(call.clone())),
                quotient.clone(),
                division_debt,
            ),
            (
                SpecExpression::Cast(Box::new(call.clone()), ProgramType::UInt64),
                converted_call(format, MachineIntegerType::UInt64, &root),
                vec![],
            ),
            (
                call_expression(format, vec![addition.clone()]),
                produced(vec![sum.clone()]),
                add_debt,
            ),
        ] {
            let mut execution = ExecutionBudget::new();
            let mut budget = SpecEvaluation::logical(&mut execution);
            budget.program_definedness = defined;
            let exports = KernelTermExport::machine_export_count();
            let paths = evaluate_spec_expression_paths_with_algebraic_bindings_in(
                SpecScope::unbound(&ExecutionState::new(), None),
                &expression,
                &PureFactContext::new(),
                &mut budget,
            )
            .unwrap();
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert_eq!(paths.len(), 1);
            assert_eq!(paths[0].value.shared(), Some(&expected));
            assert!(paths[0].facts.is_empty());
            assert_eq!(
                paths[0].obligations, debts,
                "{expression:?} defined={defined}"
            );
        }
    }
}

#[test]
fn actual_call_comparisons_preserve_operand_order_and_polarity() {
    let _session = VerificationSession::enter();
    for format in crate::kernel::machine_integer::FORMATS_32_64 {
        let expression = call_expression(format, vec![]);
        let actual = produced_paths(&expression, false).pop().unwrap().value;
        let root = KernelTerm::fixture_call(
            KernelType::Program(format.program_type()),
            "produced_call".into(),
            vec![],
        );
        let variable = roots::machine_variable(format, Variable(995832));
        let other = SpecValue::Native(roots::machine_value(format, variable.clone()));
        use CompareRelation as R;
        use ComparisonOperator as O;
        for (op, relation) in [
            (O::Equal, R::Equal),
            (O::NotEqual, R::Equal),
            (O::LessThan, R::LessThan),
            (O::LessEqual, R::LessEqual),
            (O::GreaterThan, R::GreaterThan),
            (O::GreaterEqual, R::GreaterEqual),
        ] {
            let expected = |a: &KernelTerm, b: &KernelTerm| {
                Some(Proposition::condition_is(
                    roots::root_condition::compare(format, relation, a, b),
                    op != O::NotEqual,
                ))
            };
            let exports = KernelTermExport::machine_export_count();
            for call in [
                &actual,
                &SpecValue::Native(roots::machine_value(format, root.clone())),
            ] {
                assert_eq!(
                    call.comparison(op, &other).unwrap(),
                    expected(&root, &variable),
                    "{format:?} {op:?}"
                );
                assert_eq!(
                    other.comparison(op, call).unwrap(),
                    expected(&variable, &root)
                );
            }
            // These four comparisons each carry one zero-argument call.
            // A wide predicate can materialize that leaf during fact comparison.
            let budget = if format.bits() == 64 { 4 } else { 0 };
            assert!(
                KernelTermExport::machine_export_count() - exports <= budget,
                "{format:?} {op:?}"
            );
        }
    }
}

#[test]
fn pointer_call_producers_retain_nested_arguments_and_native_metadata() {
    let _session = VerificationSession::enter();
    let class = crate::kernel::effective_type::CAccessClass::Scalar(
        crate::kernel::effective_type::CScalarClass::Int,
    );
    for (null, mode) in [false, true]
        .into_iter()
        .flat_map(|null| (0..3).map(move |mode| (null, mode)))
    {
        let pointer = Pointer::new(
            if null {
                Address::null()
            } else {
                Address::symbolic(Variable(1025100))
            },
            ProgramType::Int32.ptr(),
        )
        .with_object_class(Some(class.clone()));
        let call = |argument| SpecExpression::PureFunctionApplication {
            call: crate::kernel::SpecPureCall::fixture_with_local(
                "pointer_select".into(),
                crate::kernel::KernelType::Program(ProgramType::Int32.ptr()),
                vec![{
                    let argument = if mode == 0 {
                        SpecPureFunctionArgument::Value(argument)
                    } else {
                        SpecPureFunctionArgument::ArrayRef {
                            point: Some(SpecPoint::Current),
                            pointer: argument,
                            element_type: ProgramType::Int32,
                        }
                    };
                    if mode == 2 {
                        SpecPureFunctionArgument::ObjectPointer {
                            argument: Box::new(argument),
                            object_class: class.clone(),
                        }
                    } else {
                        argument
                    }
                }],
                crate::kernel::ProgramType::Int32.ptr(),
            ),
            pointer_result: Some(std::sync::Arc::new(PurePointerResult {
                classes: BTreeSet::new(),
                arguments: BTreeSet::from([0]),
            })),
            result_object_class: Some(class.clone()),
        };
        let expression = call(call(SpecExpression::value(ProgramValue::Pointer(
            pointer.clone(),
        ))));
        let state = ExecutionState::new();
        let retained = produced_paths_at(&state, &expression, false);
        let native = produced_paths_at(&state, &expression, true);
        // Both calls select argument zero. Null propagates without origin
        // evidence. Every non-null array argument names this exact state.
        let ty = ProgramType::Int32.ptr();
        let expected_call = |input: Pointer| {
            if null {
                return Pointer::new(Address::null(), ty)
                    .with_declared_object_class(Some(class.clone()));
            }
            let value = ProgramValue::Pointer(input);
            let argument = if mode == 0 {
                PureFunctionArgument::from(value)
            } else {
                PureFunctionArgument::ArrayRef {
                    point: Some(state.program_point().for_exact_read()),
                    pointer: value,
                    element_type: ProgramType::Int32,
                }
            };
            let application = SharedPureApplication::intern_declared(
                "pointer_select".into(),
                vec![argument],
                crate::kernel::DeclaredResultType::declared(KernelType::Program(ty)),
            );
            Pointer::new(
                Address::new(
                    AddressBase::PureFunctionApplication(application),
                    AddressOffset::constant(0),
                ),
                ty,
            )
            .with_object_class(Some(class.clone()))
        };
        let expected = expected_call(expected_call(pointer));
        for paths in [&retained, &native] {
            assert_eq!(paths.len(), 1, "mode={mode} null={null}");
            let path = &paths[0];
            assert!(path.facts.is_empty() && path.obligations.is_empty());
            assert_eq!(
                path.value.clone().into_native(),
                ProgramValue::Pointer(expected.clone())
            );
            let actual = path.value.pointer().unwrap();
            assert_eq!(actual.object_class(), Some(class.clone()));
            assert_eq!(
                actual.object_origin_evidence(),
                expected.object_origin_evidence()
            );
        }
        if !null {
            let actual = &retained[0];
            let KernelTermNode::PointerCall { call, .. } = actual.value.shared().unwrap().node()
            else {
                panic!("retained pointer call");
            };
            let KernelTermNode::Call { arguments, .. } = call.node() else {
                panic!("generic call")
            };
            let child = match arguments[0].node() {
                KernelTermNode::ArrayReference { pointer, .. } => pointer,
                _ => &arguments[0],
            };
            assert!(matches!(child.node(), KernelTermNode::PointerCall { .. }));
        }
    }
}

fn assert_call_handoff(expression: &SpecExpression, expected: &ProgramValue) {
    for disabled in [false, true] {
        let paths = produced_paths(expression, disabled);
        let [path] = paths.as_slice() else {
            panic!("one call result")
        };
        assert!(path.facts.is_empty() && path.obligations.is_empty());
        assert_eq!(&path.value.clone().into_native(), expected);
    }
}

fn boolean_call_value(name: &str, arguments: Vec<KernelTerm>) -> ProgramValue {
    let call = KernelTerm::fixture_call(KernelType::Bool, name.into(), arguments);
    ProgramValue::of_stored_bool(crate::kernel::StoredConditionTerm::from_root(call).unwrap())
}

#[test]
fn actual_boolean_call_results_retain_roots_and_native_handoff_behavior() {
    let _session = VerificationSession::enter();
    let call = |arguments| SpecExpression::PureFunctionApplication {
        call: crate::kernel::SpecPureCall::fixture(
            "produced_boolean_call".into(),
            crate::kernel::KernelType::Program(ProgramType::Bool),
            arguments,
        ),
        pointer_result: None,
        result_object_class: None,
    };
    let expression = call(vec![SpecPureFunctionArgument::Value(call_expression(
        MachineIntegerType::Int32,
        vec![],
    ))]);
    let paths = produced_paths(&expression, false);
    let root = paths[0].value.shared().expect("retained Boolean call");
    assert_eq!(root.ty(), &KernelType::Bool);
    assert_eq!(paths[0].value.program_type(), ProgramType::Bool);
    let name = "produced_boolean_call";
    let inner = KernelTerm::fixture_call(
        KernelType::Program(ProgramType::Int32),
        "produced_call".into(),
        vec![],
    );
    let expected = boolean_call_value(name, vec![inner.clone()]);
    assert_call_handoff(&expression, &expected);
    let nested = call(vec![SpecPureFunctionArgument::Value(expression.clone())]);
    let argument = KernelTerm::fixture_call(KernelType::Bool, name.into(), vec![inner]);
    assert_eq!(root, &argument);
    assert_call_handoff(&nested, &boolean_call_value(name, vec![argument]));
    for expression in [
        SpecExpression::Let {
            name: "boolean_result".into(),
            value: Box::new(expression.clone()),
            body: Box::new(SpecExpression::ProgramExpression(
                ProgramExpression::Variable("boolean_result".into()),
            )),
        },
        SpecExpression::Cast(Box::new(expression), ProgramType::Bool),
    ] {
        assert_call_handoff(&expression, &expected);
    }
}

#[test]
fn boolean_call_handoffs_retain_nested_boolean_arguments() {
    let _session = VerificationSession::enter();
    let call = |arguments| SpecExpression::PureFunctionApplication {
        call: crate::kernel::SpecPureCall::fixture_with_local(
            "boolean_handoff".into(),
            crate::kernel::KernelType::Program(ProgramType::Bool),
            arguments,
            crate::kernel::ProgramType::Bool,
        ),
        pointer_result: None,
        result_object_class: None,
    };
    let inner = call(vec![]);
    let inner_paths = produced_paths(&inner, false);
    let expected = KernelTerm::fixture_call(KernelType::Bool, "boolean_handoff".into(), vec![]);
    assert_eq!(inner_paths[0].value.shared(), Some(&expected));
    let expression = SpecExpression::Let {
        name: "b".into(),
        value: Box::new(inner),
        body: Box::new(call(vec![SpecPureFunctionArgument::Value(
            SpecExpression::ProgramExpression(ProgramExpression::Variable("b".into())),
        )])),
    };
    let paths = produced_paths(&expression, false);
    let root = paths[0].value.shared().unwrap();
    let KernelTermNode::Call { arguments, .. } = root.node() else {
        panic!()
    };
    assert_eq!(arguments, std::slice::from_ref(&expected));
    assert_call_handoff(
        &expression,
        &boolean_call_value("boolean_handoff", vec![expected]),
    );
}

#[test]
fn boolean_cell_and_comparisons_preserve_a_call_carrier() {
    let _session = VerificationSession::enter();
    let call = KernelTerm::fixture_call(KernelType::Bool, "byte_guard".into(), vec![]);
    let value = ProgramValue::of_stored_bool(StoredConditionTerm::from_root(call.clone()).unwrap());
    let ProgramValue::Bool(carrier) = &value else {
        unreachable!()
    };
    let exports = crate::kernel::KernelTermExport::machine_export_count();
    let compare = |right| {
        let Proposition::ConditionIs(condition, true) =
            bool_comparison_proposition(&value, ComparisonOperator::Equal, &right)
                .unwrap()
                .unwrap()
        else {
            panic!("Boolean comparison")
        };
        condition
    };
    assert_eq!(
        compare(ProgramValue::bool_constant(true)).root(),
        Some(&call)
    );
    let right = KernelTerm::fixture_call(KernelType::Bool, "other_guard".into(), vec![]);
    let other =
        ProgramValue::of_stored_bool(StoredConditionTerm::from_root(right.clone()).unwrap());
    assert_eq!(
        compare(other).root().unwrap().children(),
        &[call.clone(), right]
    );
    // Mixed carriers must both stay under byte tests, even when one carries a cast.
    let byte = crate::kernel::RetainedBool::byte_variable(Variable(999446));
    let expected =
        [carrier, &byte].map(|word| KernelTerm::nonzero_byte(word.operand_root().clone()));
    let mixed = ProgramValue::Bool(byte);
    let Proposition::ConditionIs(condition, false) =
        bool_comparison_proposition(&value, ComparisonOperator::NotEqual, &mixed)
            .unwrap()
            .unwrap()
    else {
        panic!("Boolean inequality")
    };
    assert_eq!(condition.root().unwrap().children(), &expected);
    let ProgramValue::Bool(byte) = &mixed else {
        unreachable!()
    };
    assert!(!byte.operand_root().has_exported_machine_leaf());
    assert!(!carrier.operand_root().has_exported_machine_leaf());
    assert_eq!(
        crate::kernel::KernelTermExport::machine_export_count(),
        exports
    );
    let context = PureFactContext::new();
    let split = |facts| {
        crate::kernel::eval::program_truthiness_paths(value.clone(), facts, vec![], &context)
    };
    let paths = split(ExecutionFacts::new());
    assert_eq!(paths.len(), 2);
    for path in paths {
        let repeated = split(path.facts);
        assert_eq!(repeated.len(), 1);
        assert_eq!(repeated[0].is_true, path.is_true);
    }
    let wide = roots::int32_value(KernelTerm::boolean_cast(
        MachineIntegerType::Int32,
        match &value {
            ProgramValue::Bool(word) => word.truth(),
            _ => unreachable!(),
        },
    ));
    let truth = StoredConditionTerm::nonzero_test(&wide).unwrap();
    assert_eq!(truth.root(), Some(&call));
    assert_eq!(truth.negated().negated().root(), Some(&call));
    let Proposition::ConditionIs(claim, true) = SpecValue::Shared(call.clone())
        .program_truth_claim()
        .unwrap()
    else {
        panic!("Boolean truth claim")
    };
    assert_eq!(claim.root(), Some(&call));
    assert!(!call.has_cached_native_argument());
}

#[test]
fn boolean_composition_producers_preserve_casts_and_comparison_rules() {
    let _session = VerificationSession::enter();
    let condition = crate::kernel::StoredConditionTerm::variable(Variable(999440));
    let native = ProgramValue::of_stored_bool(condition.clone());
    let left = SpecValue::Shared(condition.kernel_operand());
    let right_condition = crate::kernel::StoredConditionTerm::variable(Variable(999441));
    let right = SpecValue::Shared(right_condition.kernel_operand());
    let guard = Proposition::condition_is(
        crate::kernel::StoredConditionTerm::variable(Variable(999442)),
        false,
    );
    let combined = SpecValue::conditional(&guard, &left, &right, true)
        .unwrap()
        .unwrap();
    let expected = KernelTerm::boolean_if_raw([
        KernelTerm::variable(KernelType::Bool, Variable(999442)),
        right_condition.kernel_operand(),
        condition.kernel_operand(),
    ]);
    assert_eq!(combined.shared(), Some(&expected));
    let ProgramValue::Bool(result) = combined.clone().into_native() else {
        panic!("Boolean conditional")
    };
    assert_eq!(result.truth(), expected);
    for target in FORMATS
        .into_iter()
        .chain([MachineIntegerType::Int128, MachineIntegerType::UInt128])
    {
        let cast = cast(&combined, target.program_type()).unwrap();
        assert!(matches!(cast.node(), KernelTermNode::BoolCast { .. }));
        let expression = SpecExpression::Cast(
            Box::new(SpecExpression::value(native.clone())),
            target.program_type(),
        );
        let expected = KernelTerm::boolean_cast(target, condition.kernel_operand());
        for disabled in [false, true] {
            let paths = produced_paths(&expression, disabled);
            let [path] = paths.as_slice() else {
                panic!("one Boolean cast")
            };
            assert!(path.facts.is_empty() && path.obligations.is_empty());
            let result = path.value.clone().into_native();
            assert_eq!(
                result.written_integer_root(),
                Some((target, &expected)),
                "{target:?} disabled={disabled}"
            );
        }
    }
    use crate::kernel::StoredConditionTerm;
    use ComparisonOperator::{Equal, LessThan, NotEqual};
    let byte = MachineIntegerType::UInt8;
    let raw = Variable(999443);
    let byte_equality = KernelTerm::boolean_equal_raw([
        KernelTerm::nonzero_byte(KernelTerm::boolean_cast(byte, condition.kernel_operand())),
        KernelTerm::nonzero_byte(roots::machine_variable(byte, raw)),
    ]);
    let equality = StoredConditionTerm::boolean_equal_raw(condition.clone(), right_condition);
    for (other, test, positive) in [
        (right, equality, true),
        (
            SpecValue::Native(ProgramValue::Bool(
                crate::kernel::RetainedBool::byte_variable(raw),
            )),
            StoredConditionTerm::from_root(byte_equality).unwrap(),
            true,
        ),
        (
            SpecValue::Native(ProgramValue::bool_constant(true)),
            condition.clone(),
            true,
        ),
        (
            SpecValue::Shared(KernelTerm::boolean_literal(false)),
            condition,
            false,
        ),
    ] {
        for op in [Equal, NotEqual, LessThan] {
            let expected = if op == LessThan {
                Err(ExecutionLimit::BoolOrdered)
            } else {
                Ok(Some(Proposition::condition_is(
                    test.clone(),
                    (op == Equal) == positive,
                )))
            };
            assert_eq!(left.comparison(op, &other), expected);
            assert_eq!(
                SpecValue::Native(native.clone())
                    .comparison(op, &SpecValue::Native(other.clone().into_native())),
                expected
            );
        }
    }
    let integer = SpecValue::Native(roots::int32_literal_value(1));
    for op in [Equal, NotEqual, LessThan] {
        for value in [&left, &SpecValue::Native(native.clone())] {
            assert_eq!(
                value.comparison(op, &integer),
                Err(ExecutionLimit::BoolComparedWithInteger)
            );
        }
    }
}

#[test]
fn cold_native_array_argument_retains_the_entry_point_across_local_stores() {
    let _session = VerificationSession::enter();
    let local = Address::new("local:unrelated".into(), AddressOffset::constant(0));
    let pointer = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0));
    let argument = SpecPureFunctionArgument::ArrayRef {
        point: Some(SpecPoint::Current),
        pointer: SpecExpression::value(ProgramValue::typed_pointer(
            pointer,
            ProgramType::Int32.ptr(),
        )),
        element_type: ProgramType::Int32,
    };
    let entry = ExecutionState::new().begin_function_entry_memory();
    let read = |state: &ExecutionState| {
        let mut execution = ExecutionBudget::new();
        let mut budget = SpecEvaluation::logical(&mut execution);
        budget.machine_result_production_disabled = true;
        let paths = evaluate_spec_pure_function_argument_paths_in(
            SpecScope::unbound(state, None),
            &argument,
            &PureFactContext::new(),
            &mut budget,
        )
        .unwrap();
        let [path] = paths.as_slice() else {
            panic!("one argument path");
        };
        let SpecCallArgument::Native(PureFunctionArgument::ArrayRef { point, .. }) = &path.value
        else {
            panic!("native array argument");
        };
        assert_eq!(
            point.as_ref().unwrap().read_version_id(),
            entry.observation_point_id()
        );
        let SpecCallArgument::Native(argument) = &path.value else {
            unreachable!()
        };
        let root = KernelTermImport::default().argument(argument);
        assert_eq!(
            KernelTermExport::default().argument(&root).unwrap(),
            *argument
        );
        argument.clone()
    };
    let work = [4, 16, 64].map(|count| {
        let mut state = entry
            .clone()
            .with_memory(entry.memory().clone().with_block(local.base.clone(), 4));
        for value in 0..count {
            state = state
                .clone()
                .with_memory(state.memory().clone().store(local.clone(), int32(value)));
        }
        let (argument, work) = crate::instrumentation::measure_deterministic_work(|| read(&state));
        assert_eq!(argument, read(&entry));
        work
    });
    assert!(work.iter().all(|cost| *cost <= work[0] + 5), "{work:?}");
}

#[test]
fn external_array_entry_crosses_checked_local_calls_with_bounded_cold_work() {
    let _session = VerificationSession::enter();
    let array = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0));
    let local = Address::new("local:callee-write".into(), AddressOffset::constant(0));
    let other = Address::new(
        "local:other-callee-write".into(),
        AddressOffset::constant(0),
    );
    let argument = ProgramValue::typed_pointer(array.clone(), ProgramType::Int32.ptr()).into();
    let entry = ExecutionState::new().begin_function_entry_memory();
    let expected = array_ref_argument_point(&entry.program_point(), &argument);
    assert_eq!(expected.read_version_id(), entry.observation_point_id());
    let declared = entry.clone().with_memory(
        entry
            .memory()
            .clone()
            .with_block(local.base.clone(), 4)
            .with_block(other.base.clone(), 4),
    );
    let assumptions = PureFactContext::new();
    let call = |state: &ExecutionState, changed: &Address, index| {
        state.memory().clone().with_call_memory_havoc(
            Variable(index),
            &[
                crate::kernel::test_terms::int32_literal_range(local.clone(), 0, 1),
                crate::kernel::test_terms::int32_literal_range(changed.clone(), 0, 1),
            ],
            &assumptions,
            None,
        )
    };
    let work = [1, 8, 64].map(|count| {
        let mut state = declared.clone();
        for index in 0..count {
            let effects = call(&state, &other, 1011300 + index).store(local.clone(), int32(2));
            state = state.with_memory(effects);
        }
        let current = state.program_point();
        assert!(
            current
                .entry_integer_version(&array, LoadKind::Int32)
                .is_none()
        );
        let (selected, work) = crate::instrumentation::measure_deterministic_work(|| {
            array_ref_argument_point(&current, &argument)
        });
        assert_eq!(selected, expected);
        work
    });
    assert!(work.iter().all(|units| *units == work[0]), "{work:?}");

    let can_write = declared
        .clone()
        .with_memory(call(&declared, &array, 1011400));
    let wrote = declared
        .clone()
        .with_memory(declared.memory().clone().store(array, int32(9)));
    let symbolic = declared.clone().with_memory(call(
        &declared,
        &Address::symbolic(Variable(1011401)),
        1011402,
    ));
    for changed in [can_write, symbolic] {
        let point = changed.program_point();
        assert!(
            point
                .indexed_array_version(&AddressBase::ExternalArgument)
                .is_none()
        );
        assert_ne!(array_ref_argument_point(&point, &argument), expected);
        let later = changed.clone().with_memory(call(&changed, &other, 1011403));
        assert!(
            later
                .program_point()
                .indexed_array_version(&AddressBase::ExternalArgument)
                .is_none()
        );
    }

    let after_write = array_ref_argument_point(&wrote.program_point(), &argument);
    assert_eq!(after_write.read_version_id(), wrote.observation_point_id());
    assert_ne!(after_write, expected);
    let work = [1, 8, 64, 256].map(|count| {
        let mut state = wrote.clone();
        for index in 0..count {
            let effects = call(&state, &other, 1011500 + index).store(local.clone(), int32(3));
            state = state.with_memory(effects);
        }
        let (selected, work) = crate::instrumentation::measure_deterministic_work(|| {
            array_ref_argument_point(&state.program_point(), &argument)
        });
        assert_eq!(selected, after_write);
        work
    });
    assert!(work.iter().all(|units| *units == work[0]), "{work:?}");
}

#[test]
fn static_array_versions_select_their_own_write_across_disjoint_calls() {
    let _session = VerificationSession::enter();
    let g = SymbolicMemory::global_pointer("g");
    let h = SymbolicMemory::global_pointer("h");
    let pointer = |address| ProgramValue::typed_pointer(address, ProgramType::Int32.ptr());
    let g_argument = pointer(g.clone()).into();
    let h_argument = pointer(h.clone()).into();
    let entry = ExecutionState::new()
        .with_memory(
            SymbolicMemory::new()
                .with_block(g.base.clone(), 4)
                .with_block(h.base.clone(), 4),
        )
        .begin_function_entry_memory();
    let version =
        |state: &ExecutionState, pointer| array_ref_argument_point(&state.program_point(), pointer);
    let entry_h = version(&entry, &h_argument);
    assert_eq!(entry_h.read_version_id(), entry.observation_point_id());
    let written = entry
        .clone()
        .with_memory(entry.memory().clone().store(h.clone(), int32(7)));
    let written_h = version(&written, &h_argument);
    assert_eq!(written_h.read_version_id(), written.observation_point_id());
    assert_ne!(written_h, entry_h);
    assert_eq!(version(&written, &g_argument), version(&entry, &g_argument));

    let assumptions = PureFactContext::new();
    let call = |state: &ExecutionState, address: &Address, id| {
        state
            .clone()
            .with_memory(state.memory().clone().with_call_memory_havoc(
                Variable(id),
                &[crate::kernel::test_terms::int32_literal_range(
                    address.clone(),
                    0,
                    1,
                )],
                &assumptions,
                None,
            ))
    };
    let work = [1, 8, 64, 256].map(|count| {
        let mut state = written.clone();
        for index in 0..count {
            state = call(&state, &g, 1013000 + index);
        }
        let (selected, work) =
            crate::instrumentation::measure_deterministic_work(|| version(&state, &h_argument));
        assert_eq!(selected, written_h);
        assert_eq!(
            version(&state, &g_argument).read_version_id(),
            state.observation_point_id()
        );
        work
    });
    assert!(work.iter().all(|units| *units <= work[0] + 4), "{work:?}");

    let unknown = call(&written, &Address::symbolic(Variable(1013500)), 1013501);
    assert!(
        unknown
            .program_point()
            .indexed_array_version(&h.base)
            .is_none()
    );
}

#[test]
fn heap_array_versions_ignore_disjoint_local_stores() {
    let _session = VerificationSession::enter();
    let other = SymbolicMemory::local_pointer("unrelated");
    let request = Address::symbolic(Variable(1013830));
    let entry = ExecutionState::new().begin_function_entry_memory();
    let pending = entry.clone().with_memory(
        entry
            .memory()
            .clone()
            .with_block(other.base.clone(), 4)
            .with_pending_heap_allocation(
                request.clone(),
                crate::kernel::AllocationSize::int32(4),
                false,
            ),
    );
    let (memory, _, array) = pending
        .memory()
        .clone()
        .resolve_pending_heap_allocation(&request, true)
        .expect("successful allocation");
    let allocated = pending.with_memory(memory);
    let written = allocated
        .clone()
        .with_memory(allocated.memory().clone().store(array.clone(), int32(7)));
    let argument = ProgramValue::typed_pointer(array.clone(), ProgramType::Int32.ptr()).into();
    let expected = written.observation_point_id();
    let samples = [1, 8, 64, 256].map(|count| {
        let mut state = written.clone();
        for index in 0..count {
            let memory = state.memory().clone().store(other.clone(), int32(index));
            state = state.with_memory(memory);
        }
        crate::kernel::resource_tracker::clear_version_memos();
        let point = state.program_point();
        let (version, work) = crate::instrumentation::measure_deterministic_work(|| {
            array_ref_argument_point(&point, &argument)
        });
        (version.read_version_id(), work)
    });
    let work = samples.map(|(_, work)| work);
    assert!(work.iter().all(|units| *units <= work[0] + 4), "{work:?}");
    assert!(
        samples.iter().all(|(version, _)| *version == expected),
        "{samples:?}"
    );

    let rewritten = written
        .clone()
        .with_memory(written.memory().clone().store(array.clone(), int32(7)));
    assert_eq!(
        array_ref_argument_point(&rewritten.program_point(), &argument).read_version_id(),
        rewritten.observation_point_id(),
    );
    assert_ne!(rewritten.observation_point_id(), expected);
    let memory = rewritten
        .memory()
        .clone()
        .free_heap_block(&array, &PureFactContext::new())
        .expect("free the live allocation");
    let freed = rewritten.with_memory(memory);
    assert!(
        freed
            .program_point()
            .indexed_array_version(&array.base)
            .is_none()
    );
}

#[test]
fn automatic_array_versions_select_writes_across_disjoint_local_effects() {
    let _session = VerificationSession::enter();
    let array = SymbolicMemory::local_pointer("array");
    let other = SymbolicMemory::local_pointer("other");
    let argument = ProgramValue::typed_pointer(array.clone(), ProgramType::Int32.ptr()).into();
    let entry = ExecutionState::new().begin_function_entry_memory();
    let declared = entry.clone().with_memory(
        entry
            .memory()
            .clone()
            .with_block(array.base.clone(), 4)
            .with_block(other.base.clone(), 4),
    );
    let assumptions = PureFactContext::new();
    let call = |state: &ExecutionState, address: &Address, id| {
        state
            .clone()
            .with_memory(state.memory().clone().with_call_memory_havoc(
                Variable(id),
                &[crate::kernel::test_terms::int32_literal_range(
                    address.clone(),
                    0,
                    1,
                )],
                &assumptions,
                None,
            ))
    };
    let version =
        |state: &ExecutionState| array_ref_argument_point(&state.program_point(), &argument);
    let write = |state: &ExecutionState| {
        state
            .clone()
            .with_memory(state.memory().clone().store(array.clone(), int32(7)))
    };
    let unknown = call(&declared, &Address::symbolic(Variable(1013600)), 1013601);
    assert!(
        unknown
            .program_point()
            .indexed_array_version(&array.base)
            .is_none()
    );

    let first = write(&unknown);
    let expected = version(&first);
    assert_eq!(expected.read_version_id(), first.observation_point_id());
    let second = write(&first);
    assert_eq!(first.memory(), second.memory());
    assert_ne!(expected, version(&second));
    let ended = second.clone().with_memory(
        second
            .memory()
            .clone()
            .store(array.clone(), int32(8))
            .without_local_block(&array.base),
    );
    assert!(
        ended
            .program_point()
            .indexed_array_version(&array.base)
            .is_none()
    );

    let work = [1, 8, 64, 256].map(|count| {
        let mut state = first.clone();
        for index in 0..count {
            state = call(&state, &other, 1013700 + index);
        }
        let (observed, work) =
            crate::instrumentation::measure_deterministic_work(|| version(&state));
        assert_eq!(observed, expected);
        work
    });
    assert!(work.iter().all(|units| *units <= work[0] + 4), "{work:?}");
}

#[test]
fn pure_function_array_keeps_its_selected_point_without_an_indexed_version() {
    let _session = VerificationSession::enter();
    let array = Address::symbolic(Variable(1013811));
    let pointer = SpecValue::retain_formed_pointer(ProgramValue::typed_pointer(
        array.clone(),
        ProgramType::Int32.ptr(),
    ));
    let argument = SpecPureFunctionArgument::ArrayRef {
        point: Some(SpecPoint::Current),
        pointer: SpecExpression::value(pointer.clone()),
        element_type: ProgramType::Int32,
    };
    let first = ExecutionState::new().begin_function_entry_memory();
    let second = ExecutionState::new().begin_function_entry_memory();
    assert_eq!(first.memory(), second.memory());

    for native in [false, true] {
        for state in [&first, &second] {
            assert!(
                state
                    .program_point()
                    .indexed_array_version(&array.base)
                    .is_none()
            );
            let mut execution = ExecutionBudget::new();
            let mut budget = SpecEvaluation::logical(&mut execution);
            budget.machine_result_production_disabled = native;
            let paths = evaluate_spec_pure_function_argument_paths_in(
                SpecScope::unbound(state, None),
                &argument,
                &PureFactContext::new(),
                &mut budget,
            )
            .unwrap();
            let [path] = paths.as_slice() else {
                panic!("one array argument path");
            };
            let point = match &path.value {
                SpecCallArgument::Native(PureFunctionArgument::ArrayRef { point, .. })
                    if native =>
                {
                    point
                }
                SpecCallArgument::Shared(root) if !native => {
                    let KernelTermNode::ArrayReference {
                        point,
                        pointer: selected,
                        ..
                    } = root.node()
                    else {
                        panic!("retained array reference");
                    };
                    assert_eq!(Some(selected), pointer.shared());
                    assert!(!selected.has_cached_native_argument());
                    point
                }
                _ => panic!("expected the requested array argument representation"),
            };
            assert_eq!(
                point.as_ref().unwrap().read_version_id(),
                state.observation_point_id()
            );
        }
    }
}

#[test]
fn declared_predicate_array_keeps_its_selected_point_without_an_indexed_version() {
    let _session = VerificationSession::enter();
    let array = Address::symbolic(Variable(1013810));
    let arguments = [SpecPredicateArgument::ArrayRef {
        point: SpecPoint::Current,
        whole_state: false,
        pointer: SpecExpression::value(ProgramValue::typed_pointer(
            array.clone(),
            ProgramType::Int32.ptr(),
        )),
    }];
    let first = ExecutionState::new().begin_function_entry_memory();
    let second = ExecutionState::new().begin_function_entry_memory();
    assert_eq!(first.memory(), second.memory());

    for state in [&first, &second] {
        assert!(
            state
                .program_point()
                .indexed_array_version(&array.base)
                .is_none()
        );
        let mut execution = ExecutionBudget::new();
        let paths = lower_spec_predicate_proposition_at_state_in(
            SpecScope::unbound(state, None),
            "array_predicate",
            &arguments,
            false,
            None,
            &PureFactContext::new(),
            &mut SpecEvaluation::logical(&mut execution),
        )
        .unwrap();
        let [path] = paths.as_slice() else {
            panic!("one predicate path");
        };
        let Proposition::Predicate { arguments, .. } = &path.proposition else {
            panic!("declared predicate");
        };
        let [_, Term::ArrayReadPoint(point), Term::ProgramValue(_)] = arguments.as_slice() else {
            panic!("array argument retains a point");
        };
        assert_eq!(point.read_version_id(), state.observation_point_id());
    }
}

#[test]
fn declared_predicate_array_names_its_entry_point_after_local_calls() {
    let _session = VerificationSession::enter();
    let array = Address::new(AddressBase::ExternalArgument, AddressOffset::constant(0));
    let local = Address::new("local:callee-write".into(), AddressOffset::constant(0));
    let arguments = [SpecPredicateArgument::ArrayRef {
        point: SpecPoint::Current,
        whole_state: false,
        pointer: SpecExpression::value(ProgramValue::typed_pointer(
            array.clone(),
            ProgramType::Int32.ptr(),
        )),
    }];
    let assumptions = PureFactContext::new();
    let lower = |state: &ExecutionState| {
        let mut execution = ExecutionBudget::new();
        let paths = lower_spec_predicate_proposition_at_state_in(
            SpecScope::unbound(state, None),
            "array_predicate",
            &arguments,
            false,
            None,
            &assumptions,
            &mut SpecEvaluation::logical(&mut execution),
        )
        .unwrap();
        let [path] = paths.as_slice() else {
            panic!("one predicate path");
        };
        path.proposition.clone()
    };
    let entry = ExecutionState::new().begin_function_entry_memory();
    let expected = lower(&entry);
    let Proposition::Predicate { arguments, .. } = &expected else {
        panic!("declared predicate");
    };
    let [_, Term::ArrayReadPoint(point), Term::ProgramValue(_)] = arguments.as_slice() else {
        panic!("array argument retains a point");
    };
    assert_eq!(point.read_version_id(), entry.observation_point_id());
    let independent = ExecutionState::new().begin_function_entry_memory();
    assert_eq!(entry.memory(), independent.memory());
    assert_ne!(expected, lower(&independent));

    let call = |state: &ExecutionState, changed: &Address, index| {
        state
            .clone()
            .with_memory(state.memory().clone().with_call_memory_havoc(
                Variable(index),
                &[crate::kernel::test_terms::int32_literal_range(
                    changed.clone(),
                    0,
                    1,
                )],
                &assumptions,
                None,
            ))
    };
    let work = [1, 8, 64].map(|count| {
        let mut state = entry
            .clone()
            .with_memory(entry.memory().clone().with_block(local.base.clone(), 4));
        for index in 0..count {
            state = call(&state, &local, 1011700 + index);
        }
        let (lowered, work) = crate::instrumentation::measure_deterministic_work(|| lower(&state));
        assert_eq!(lowered, expected);
        work
    });
    assert!(work.iter().all(|units| *units == work[0]), "{work:?}");
    assert_ne!(lower(&call(&entry, &array, 1011800)), expected);
}
