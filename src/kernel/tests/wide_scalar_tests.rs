use super::*;
use crate::kernel::MachineCastSpelling;
use crate::kernel::binary_node;
use crate::kernel::test_terms::*;

use num_bigint::BigInt;

fn evaluated(expression: ProgramExpression) -> ExpressionOutcome {
    let theorem = prove_program_expression_evaluation(ExecutionState::new(), expression).unwrap();
    let Proposition::ProgramExpressionEvaluates { outcome, .. } = theorem.proposition() else {
        panic!("expected expression evaluation");
    };
    let native_outcome = outcome.old_form();
    let outcome = &native_outcome;
    outcome.clone().map_value(Into::into)
}

#[test]
fn wide_scalar_literals_preserve_full_payload_and_exact_integer_observations() {
    for (ty, integer) in [
        (MachineIntegerType::Int128, BigInt::from(i128::MIN)),
        (MachineIntegerType::Int128, BigInt::from(i128::MAX)),
        (MachineIntegerType::Int128, BigInt::from(-1)),
        (MachineIntegerType::UInt128, BigInt::from(u128::MAX)),
        (MachineIntegerType::UInt128, BigInt::from(1u128 << 64)),
        (MachineIntegerType::UInt128, BigInt::from(0)),
    ] {
        let constant = MachineIntegerConstant::from_integer(ty.format(), &integer).unwrap();
        let value = ty.constant_value(constant).unwrap();
        assert_eq!(value.program_type(), ty.program_type());
        assert_eq!(value.byte_width(), 16);
        assert_eq!(ty.program_type().byte_width(), 16);
        assert_eq!(ty.program_type().abi_alignment(), 16);
        assert_eq!(ty.constant_from_value(&value), Some(constant));
        let term = ty.constant_term(constant).unwrap();
        assert_eq!(term.as_const(), None);
        assert_eq!(term.int64_as_const(), None);
        assert_eq!(term.uint64_as_const(), None);
        assert_eq!(
            IntegerTerm::from_machine(ty, crate::kernel::MachineOperandView::Old(&term))
                .unwrap()
                .as_const(),
            Some(&integer)
        );
        assert_eq!(
            evaluated(ProgramExpression::value(value.clone())),
            ExpressionOutcome::Value(value)
        );
    }
    assert_eq!(
        evaluated(crate::kernel::program_expression::int128_literal(i128::MIN)),
        evaluated(ProgramExpression::value(
            MachineIntegerType::Int128
                .constant_value(
                    MachineIntegerConstant::from_signed(
                        MachineIntegerType::Int128.format(),
                        i128::MIN
                    )
                    .unwrap()
                )
                .unwrap()
        ))
    );
    assert_eq!(
        evaluated(crate::kernel::program_expression::uint128_literal(
            u128::MAX
        )),
        evaluated(ProgramExpression::value(
            MachineIntegerType::UInt128
                .constant_value(
                    MachineIntegerConstant::from_unsigned(
                        MachineIntegerType::UInt128.format(),
                        u128::MAX
                    )
                    .unwrap()
                )
                .unwrap()
        ))
    );
}

#[test]
fn wide_scalar_locals_declare_assign_and_return_without_word_truncation() {
    for (ty, literal) in [
        (
            ProgramType::Int128,
            crate::kernel::program_expression::int128_literal(i128::MIN),
        ),
        (
            ProgramType::UInt128,
            crate::kernel::program_expression::uint128_literal(u128::MAX),
        ),
    ] {
        let ExpressionOutcome::Value(expected) = evaluated(literal.clone()) else {
            unreachable!()
        };
        let statement = program_seq(
            program_declare("wide", ty),
            program_seq(
                program_assign("wide", literal),
                program_return(crate::kernel::program_expression::variable("wide")),
            ),
        );
        let theorem =
            prove_execution_statement_execution(ExecutionState::new(), statement).unwrap();
        let Proposition::ProgramStatementVerifies { outcome, .. } = theorem.proposition() else {
            unreachable!()
        };
        let StatementOutcome::Return { value, state } = outcome else {
            panic!("{outcome:?}");
        };
        assert_eq!(value.native().as_ref(), &expected);
        assert_eq!(state.locals.get_native("wide").as_deref(), Some(&expected));
    }
}

#[test]
fn wide_scalar_symbolic_identity_substitution_and_observation_preserve_type() {
    for ty in [MachineIntegerType::Int128, MachineIntegerType::UInt128] {
        let variable = Variable(148_001);
        let value = symbolic_call_result(ty.program_type(), variable);
        let state = ExecutionState::new().with_local("wide", value.clone());
        let theorem = prove_program_expression_evaluation(
            state,
            crate::kernel::program_expression::variable("wide"),
        )
        .unwrap();
        let Proposition::ProgramExpressionEvaluates { outcome, .. } = theorem.proposition() else {
            unreachable!()
        };
        let native_outcome = outcome.old_form();
        let outcome = &native_outcome;
        assert_eq!(outcome, &ExpressionOutcome::Value(value.clone()));
        let term = int32_var(variable);
        let observation =
            IntegerTerm::from_machine(ty, crate::kernel::MachineOperandView::Old(&old_word(&term)))
                .unwrap();
        let IntegerTerm::Machine(observed) = observation else {
            unreachable!()
        };
        assert_eq!(observed.ty(), ty);
        let (min, max) = ty.format().bounds();
        for integer in [min, max] {
            let constant = MachineIntegerConstant::from_integer(ty.format(), &integer).unwrap();
            let substituted = substitute_bitvector_variable_in_program_value(
                &value,
                variable,
                &crate::kernel::proof::term_rewrite::written_replacement_root(
                    &ty.constant_term(constant).unwrap(),
                ),
            );
            assert_eq!(ty.constant_from_value(&substituted), Some(constant));
            assert_eq!(substituted.program_type(), ty.program_type());
        }
    }
}

#[test]
fn wide_scalar_rejects_legacy_carriers_and_unsupported_arithmetic() {
    let assert_mismatch = |expression| {
        assert_eq!(
            evaluated(expression),
            ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch)
        )
    };
    for ty in [MachineIntegerType::Int128, MachineIntegerType::UInt128] {
        let other = if ty == MachineIntegerType::Int128 {
            MachineIntegerType::UInt128
        } else {
            MachineIntegerType::Int128
        };
        let wrong = old_root(
            other,
            &other
                .constant_term(MachineIntegerConstant::from_unsigned(other.format(), 1).unwrap())
                .unwrap(),
        );
        for term in [
            int32_literal(1),
            int64_literal(1),
            uint64_literal(1),
            wrong,
            int32_binary(
                crate::kernel::MachineBinaryOp::Add,
                int32_var(Variable(148_002)),
                int32_literal(1),
            ),
        ] {
            assert!(
                IntegerTerm::from_machine(
                    ty,
                    crate::kernel::MachineOperandView::Old(&old_word(&term))
                )
                .is_none()
            );
            let value = ty
                .value_from_term(old_word(&term))
                .expect("written wrong-format word");
            assert_mismatch(ProgramExpression::value(value));
        }
    }
    for expression in [
        crate::kernel::program_expression::add(
            crate::kernel::program_expression::int128_literal(1),
            crate::kernel::program_expression::int128_literal(2),
        ),
        crate::kernel::program_expression::multiply(
            crate::kernel::program_expression::uint128_literal(1),
            crate::kernel::program_expression::uint128_literal(2),
        ),
        crate::kernel::program_expression::subtract(
            crate::kernel::program_expression::int128_literal(1),
            crate::kernel::program_expression::int128_literal(2),
        ),
    ] {
        assert_mismatch(expression);
    }
    let value = symbolic_call_result(ProgramType::UInt128, Variable(148_003));
    assert_eq!(LoadKind::of_value(&value), Some(LoadKind::UInt128));
    assert_eq!(
        LoadKind::of_type(ProgramType::UInt128),
        Some(LoadKind::UInt128)
    );
    assert_eq!(
        ProgramType::UInt128.pointer_to(),
        Some(ProgramType::UInt128Pointer)
    );
}

#[test]
fn wide_scalar_truthiness_uses_all_bits_and_retains_symbolic_guards() {
    for (expression, expected) in [
        (crate::kernel::program_expression::uint128_literal(0), 1),
        (
            crate::kernel::program_expression::uint128_literal(1u128 << 64),
            0,
        ),
        (
            crate::kernel::program_expression::uint128_literal(u128::MAX),
            0,
        ),
        (
            crate::kernel::program_expression::int128_literal(i128::MIN),
            0,
        ),
        (crate::kernel::program_expression::int128_literal(0), 1),
    ] {
        assert_eq!(
            evaluated(crate::kernel::program_expression::not(expression)),
            ExpressionOutcome::Value(int32_value(expected))
        );
    }
    let state = ExecutionState::new().with_local(
        "wide",
        symbolic_call_result(ProgramType::UInt128, Variable(148_004)),
    );
    let expression =
        crate::kernel::program_expression::not(crate::kernel::program_expression::variable("wide"));
    let paths = evaluate_program_expression_paths(
        &state,
        &expression,
        &PureFactContext::new(),
        &mut ExecutionBudget::for_program_expression(&expression),
    )
    .unwrap();
    assert_eq!(paths.len(), 2);
    for path in paths {
        assert!(matches!(
            path.outcome,
            ExpressionOutcome::Value(ProgramValue::Int32(_))
        ));
        assert!(path.facts.iter().any(|fact| matches!(
            fact.proposition().written_integer_comparison().as_ref(),
            Some((crate::kernel::IntegerComparisonOperator::Equal, _, _))
        )));
    }
}

#[test]
fn wide_scalar_boolean_cast_observes_high_bits_without_narrowing() {
    for (input, expected) in [
        (crate::kernel::program_expression::uint128_literal(0), 0),
        (
            crate::kernel::program_expression::uint128_literal(1u128 << 64),
            1,
        ),
        (
            crate::kernel::program_expression::uint128_literal(u128::MAX),
            1,
        ),
        (
            crate::kernel::program_expression::int128_literal(i128::MIN),
            1,
        ),
    ] {
        assert_eq!(
            evaluated(crate::kernel::program_expression::cast(
                input,
                ProgramType::Bool
            )),
            ExpressionOutcome::Value(ProgramValue::bool_constant(expected == 1))
        );
    }
}

#[test]
fn wide_scalar_function_parameters_and_returns_keep_caller_storage() {
    for (ty, argument) in [
        (
            ProgramType::Int128,
            crate::kernel::program_expression::int128_literal(i128::MIN),
        ),
        (
            ProgramType::UInt128,
            crate::kernel::program_expression::uint128_literal(u128::MAX),
        ),
    ] {
        let function = program_function(
            ty,
            "wide_identity",
            vec![program_parameter("input", ty)],
            program_return(crate::kernel::program_expression::variable("input")),
        );
        let state = ExecutionState::new().with_local("caller", int32_value(99));
        let expected = evaluated(argument.clone());
        let theorem = prove_symbolic_program_function_execution(
            state.clone(),
            function,
            vec![argument],
            PureFactContext::new(),
        )
        .unwrap();
        let Proposition::ProgramFunctionVerifies { outcome, .. } = theorem.proposition() else {
            unreachable!()
        };
        let FunctionOutcome::Return {
            value,
            state: returned,
        } = outcome
        else {
            panic!("{outcome:?}");
        };
        assert_eq!(
            ExpressionOutcome::Value(value.clone().into_native()),
            expected
        );
        assert_eq!(**returned, state);
    }
}

#[test]
fn wide_cast_widening_preserves_integer_observation_but_narrowing_does_not() {
    for source in [
        MachineIntegerType::Int8,
        MachineIntegerType::UInt8,
        MachineIntegerType::Int16,
        MachineIntegerType::UInt16,
        MachineIntegerType::Int32,
        MachineIntegerType::UInt32,
        MachineIntegerType::Int64,
        MachineIntegerType::UInt64,
    ] {
        let term = int32_var(Variable(149_003));
        let wide = OldMachineTerm::machine_integer_cast(
            source,
            MachineIntegerType::Int128,
            old_word(&term.clone()),
        );
        // The observation keeps its widening as written; its value is the
        // operand's by rule W.
        let observed = IntegerTerm::from_machine(
            MachineIntegerType::Int128,
            crate::kernel::MachineOperandView::Old(&wide),
        )
        .unwrap();
        let original = IntegerTerm::from_machine(
            source,
            crate::kernel::MachineOperandView::Old(&old_word(&term)),
        )
        .unwrap();
        assert_ne!(observed, original);
        assert_eq!(observed.value_read(), &original);
    }
    let term = int32_var(Variable(149_004));
    let narrowed = OldMachineTerm::machine_integer_cast(
        MachineIntegerType::UInt128,
        MachineIntegerType::Int64,
        old_word(&term.clone()),
    );
    let observation = IntegerTerm::from_machine(
        MachineIntegerType::Int64,
        crate::kernel::MachineOperandView::Old(&narrowed),
    )
    .unwrap();
    assert_ne!(
        observation.value_read(),
        &IntegerTerm::from_machine(
            MachineIntegerType::UInt128,
            crate::kernel::MachineOperandView::Old(&old_word(&term))
        )
        .unwrap()
    );
    let IntegerTerm::Machine(machine) = observation else {
        unreachable!()
    };
    assert_eq!(machine.ty(), MachineIntegerType::Int64);
    assert!(matches!(
        machine.value(),
        OldMachineTerm::Cast {
            spelling: MachineCastSpelling::Generic,
            from: MachineIntegerType::UInt128,
            to: MachineIntegerType::Int64,
            ..
        }
    ));
}

#[test]
fn wide_cast_runtime_preserves_modulo_policy_and_operand_definedness() {
    assert_eq!(
        evaluated(crate::kernel::program_expression::integer_cast_modulo(
            crate::kernel::program_expression::int128_literal(-1),
            ProgramType::UInt64
        )),
        evaluated(crate::kernel::program_expression::uint64_literal(u64::MAX))
    );
    assert_eq!(
        evaluated(crate::kernel::program_expression::integer_cast_modulo(
            crate::kernel::program_expression::uint128_literal(u128::MAX),
            ProgramType::Int64
        )),
        evaluated(crate::kernel::program_expression::int64_literal(-1))
    );
    assert_eq!(
        evaluated(crate::kernel::program_expression::integer_cast_modulo(
            crate::kernel::program_expression::int64_literal(-1),
            ProgramType::UInt128
        )),
        evaluated(crate::kernel::program_expression::uint128_literal(
            u128::MAX
        ))
    );
    assert_eq!(
        evaluated(crate::kernel::program_expression::cast(
            crate::kernel::program_expression::uint64_literal(u64::MAX),
            ProgramType::Int128
        )),
        evaluated(crate::kernel::program_expression::int128_literal(
            i128::from(u64::MAX)
        ))
    );
    assert_eq!(
        evaluated(crate::kernel::program_expression::cast(
            crate::kernel::program_expression::int128_literal(-1),
            ProgramType::UInt64
        )),
        evaluated(crate::kernel::program_expression::uint64_literal(u64::MAX))
    );
    assert!(
        prove_program_expression_evaluation(
            ExecutionState::new(),
            crate::kernel::program_expression::cast(
                crate::kernel::program_expression::uint128_literal(u128::MAX),
                ProgramType::Int64
            ),
        )
        .is_none()
    );
    assert!(matches!(
        evaluated(crate::kernel::program_expression::integer_cast_modulo(
            crate::kernel::program_expression::divide(
                crate::kernel::program_expression::int64_literal(1),
                crate::kernel::program_expression::int64_literal(0)
            ),
            ProgramType::Int128
        )),
        ExpressionOutcome::UndefinedBehavior(_)
    ));
    assert!(matches!(
        evaluated(crate::kernel::program_expression::integer_cast_modulo(
            crate::kernel::program_expression::add(
                crate::kernel::program_expression::int64_literal(i64::MAX),
                crate::kernel::program_expression::int64_literal(1)
            ),
            ProgramType::Int128
        )),
        ExpressionOutcome::UndefinedBehavior(_)
    ));
}

#[test]
fn wide_cast_specification_signed_narrowing_keeps_both_range_obligations() {
    let mut none = Vec::new();
    assert!(
        crate::kernel::eval::coerce_program_value_to_type(
            crate::kernel::MachineIntegerType::Int128.symbolic_value(Variable(149_005)),
            ProgramType::Int64,
            &mut none,
            &PureFactContext::new(),
        )
        .is_some()
            && none.is_empty()
    );
    // A specification's conversion owes the range; C's owes nothing.
    let coerce_program_value_to_type =
        |value, target, obligations: &mut Vec<ProofObligation>, assumptions: &PureFactContext| {
            crate::kernel::eval::coerce_program_value_to_type_as(
                value,
                target,
                crate::kernel::eval::IntegerConversion::Checked,
                obligations,
                assumptions,
            )
        };
    let value = crate::kernel::MachineIntegerType::Int128.symbolic_value(Variable(149_005));
    let mut obligations = Vec::new();
    let result = coerce_program_value_to_type(
        value,
        ProgramType::Int64,
        &mut obligations,
        &PureFactContext::new(),
    )
    .unwrap();
    assert_eq!(result.program_type(), ProgramType::Int64);
    assert_eq!(obligations.len(), 2);
    for kind in [true, false] {
        assert!(obligations.iter().any(|obligation| {
            match obligation.proposition().written_integer_comparison() {
                Some((crate::kernel::IntegerComparisonOperator::GreaterEqual, _, true)) => kind,
                Some((crate::kernel::IntegerComparisonOperator::LessEqual, _, true)) => !kind,
                _ => false,
            }
        }));
    }
    let bounds: Vec<_> = obligations
        .iter()
        .map(|obligation| obligation.proposition().clone())
        .collect();
    for provided in 0..=2 {
        let mut assumptions = PureFactContext::new();
        for proposition in &bounds[..provided] {
            let Proposition::ConditionIs(condition, true) = proposition else {
                unreachable!()
            };
            assumptions = assumptions.assume_condition_field(condition.clone(), true);
        }
        let mut remaining = Vec::new();
        let result = coerce_program_value_to_type(
            crate::kernel::MachineIntegerType::Int128.symbolic_value(Variable(149_005)),
            ProgramType::Int64,
            &mut remaining,
            &assumptions,
        )
        .unwrap();
        assert_eq!(result.program_type(), ProgramType::Int64);
        assert_eq!(remaining.len(), 2 - provided);
    }
    let value = crate::kernel::MachineIntegerType::Int128.symbolic_value(Variable(149_005));
    assert!(
        crate::kernel::machine_integer::conversion::convert_value(value, MachineIntegerType::Int64)
            .is_some()
    );
}

#[test]
fn wide_cast_function_argument_widens_and_return_narrows_without_truncating_early() {
    let function = program_function(
        ProgramType::UInt64,
        "wide_cast_call",
        vec![program_parameter("input", ProgramType::Int128)],
        program_return(crate::kernel::program_expression::integer_cast_modulo(
            crate::kernel::program_expression::variable("input"),
            ProgramType::UInt64,
        )),
    );
    let theorem = prove_symbolic_program_function_execution(
        ExecutionState::new(),
        function,
        vec![crate::kernel::program_expression::int64_literal(-1)],
        PureFactContext::new(),
    )
    .unwrap();
    assert!(matches!(
        theorem.proposition(),
        Proposition::ProgramFunctionVerifies {
            outcome: FunctionOutcome::Return {
                value,
                ..
            },
            ..
        } if matches!(value.native().as_ref(), ProgramValue::UInt64(word) if crate::kernel::MachineOperandView::Shared(word.operand_root()).uint64_constant() == Some(u64::MAX))
    ));
}

#[test]
fn wide_cast_hostile_metadata_and_word_payloads_are_rejected_locally() {
    for term in [
        OldMachineTerm::Cast {
            spelling: MachineCastSpelling::Generic,
            from: MachineIntegerType::Int64,
            to: MachineIntegerType::UInt128,
            value: Box::new(old_word(&int32_var(Variable(149_006)))),
        },
        OldMachineTerm::Cast {
            spelling: MachineCastSpelling::Generic,
            from: MachineIntegerType::Int128,
            to: MachineIntegerType::Int128,
            value: Box::new(old_word(&int32_literal(1))),
        },
        OldMachineTerm::Cast {
            spelling: MachineCastSpelling::Generic,
            from: MachineIntegerType::Int64,
            to: MachineIntegerType::Int128,
            value: Box::new(old_word(&uint64_literal(1))),
        },
        OldMachineTerm::Cast {
            spelling: MachineCastSpelling::Generic,
            from: MachineIntegerType::Int64,
            to: MachineIntegerType::Int128,
            value: Box::new(OldMachineTerm::Cast {
                spelling: MachineCastSpelling::Generic,
                from: MachineIntegerType::Int32,
                to: MachineIntegerType::Int64,
                value: Box::new(old_word(&int64_literal(1))),
            }),
        },
    ] {
        assert!(!MachineIntegerType::Int128.accepts_wide_term(&term));
        assert_eq!(
            evaluated(ProgramExpression::value(
                crate::kernel::ExecutionValue::Shared(
                    crate::kernel::KernelTerm::owned_written_machine_operand(
                        MachineIntegerType::Int128,
                        term
                    ),
                )
            )),
            ExpressionOutcome::RuntimeError(RuntimeError::TypeMismatch)
        );
    }
    let wrong_format = crate::kernel::StoredMachineTerm::from_root(
        crate::kernel::KernelTerm::written_machine_literal(MachineIntegerType::UInt128, u128::MAX),
    )
    .unwrap();
    // The checked Int64 payload rejects this word before it can reach the cast.
    assert_eq!(
        crate::kernel::int64(wrong_format.clone()),
        Err(wrong_format)
    );
}

#[test]
fn wide_cast_canonicalization_keeps_source_load_width_and_memory_dependencies() {
    let pointer = Address::new("wide-cast-source".into(), AddressOffset::constant(0));
    let memory = SymbolicMemory::new()
        .with_block("wide-cast-source", 4)
        .store(
            pointer.clone(),
            crate::kernel::test_terms::int32_literal_value((-1i32) as u32),
        );
    let load = int32_read(ProgramPoint::at(&(intern_memory(memory))), pointer);
    let wide = OldMachineTerm::machine_integer_cast(
        MachineIntegerType::Int32,
        MachineIntegerType::Int128,
        old_word(&load),
    );
    assert_eq!(
        crate::kernel::api::canonicalize_atomic_loads(&wide),
        MachineIntegerType::Int128
            .constant_term(
                MachineIntegerConstant::from_signed(MachineIntegerType::Int128.format(), -1)
                    .unwrap()
            )
            .unwrap()
    );
}

#[test]
fn uint64_to_int64_specification_cast_requires_exact_representable_range() {
    let bits = int32_var(Variable(149_100));
    let mut none = Vec::new();
    assert_eq!(
        crate::kernel::eval::coerce_program_value_to_type(
            ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_root(bits.clone())),
            ProgramType::Int64,
            &mut none,
            &PureFactContext::new(),
        ),
        Some(ProgramValue::Int64(
            crate::kernel::RetainedInt64::from_test_root(bits.clone())
        ))
    );
    assert!(none.is_empty());
    // A specification's conversion owes the range; C's owes nothing.
    let coerce_program_value_to_type =
        |value, target, obligations: &mut Vec<ProofObligation>, assumptions: &PureFactContext| {
            crate::kernel::eval::coerce_program_value_to_type_as(
                value,
                target,
                crate::kernel::eval::IntegerConversion::Checked,
                obligations,
                assumptions,
            )
        };
    let bound = Proposition::condition_is(
        root_condition::uint64_less_equal(bits.clone(), uint64_literal(i64::MAX as u64)),
        true,
    );
    let mut obligations = Vec::new();
    let result = coerce_program_value_to_type(
        ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_root(bits.clone())),
        ProgramType::Int64,
        &mut obligations,
        &PureFactContext::new(),
    )
    .unwrap();
    assert_eq!(
        result,
        ProgramValue::Int64(crate::kernel::RetainedInt64::from_test_root(bits.clone()))
    );
    assert_eq!(obligations.len(), 1);
    assert_eq!(obligations[0].proposition(), &bound);
    assert_eq!(
        obligations[0].context(),
        Some("int64 narrowing upper bound")
    );
    let assumptions = PureFactContext::new().assume_proposition(bound);
    let mut remaining = Vec::new();
    assert_eq!(
        coerce_program_value_to_type(
            ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_root(bits.clone())),
            ProgramType::Int64,
            &mut remaining,
            &assumptions
        ),
        Some(result)
    );
    assert!(remaining.is_empty());
    let weaker = Proposition::condition_is(
        root_condition::uint64_less_equal(bits.clone(), uint64_literal((i64::MAX as u64) + 1)),
        true,
    );
    let mut remaining = Vec::new();
    coerce_program_value_to_type(
        ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_root(bits)),
        ProgramType::Int64,
        &mut remaining,
        &PureFactContext::new().assume_proposition(weaker),
    )
    .unwrap();
    assert_eq!(remaining.len(), 1);
    for value in [0, 1, i64::MAX as u64] {
        assert_eq!(
            evaluated(crate::kernel::program_expression::cast(
                crate::kernel::program_expression::uint64_literal(value),
                ProgramType::Int64
            )),
            evaluated(crate::kernel::program_expression::int64_literal(
                value as i64
            ))
        );
    }
    for value in [(i64::MAX as u64) + 1, u64::MAX] {
        assert!(
            prove_program_expression_evaluation(
                ExecutionState::new(),
                crate::kernel::program_expression::cast(
                    crate::kernel::program_expression::uint64_literal(value),
                    ProgramType::Int64
                ),
            )
            .is_none(),
            "an out-of-range checked cast cannot discharge its range obligation"
        );
        assert_eq!(
            evaluated(crate::kernel::program_expression::integer_cast_modulo(
                crate::kernel::program_expression::uint64_literal(value),
                ProgramType::Int64
            )),
            evaluated(crate::kernel::program_expression::int64_literal(
                value as i64
            ))
        );
    }
}

#[test]
fn wide_cached_load_canonicalization_preserves_kind_and_all_bits() {
    for signed in [false, true] {
        let pointer = Address::new("wide-cached-read".into(), AddressOffset::constant(0));
        let bits = if signed {
            int64_literal(0x1_0000_0001)
        } else {
            uint64_literal(0x1_0000_0001)
        };
        let value = if signed {
            ProgramValue::Int64(crate::kernel::RetainedInt64::from_test_root(bits.clone()))
        } else {
            ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_root(bits.clone()))
        };
        let memory = intern_memory(
            SymbolicMemory::new()
                .with_block("wide-cached-read", 8)
                .store(pointer.clone(), value),
        );
        let load = |kind| {
            OldMachineTerm::read_named(ProgramPoint::at(&memory), Box::new(pointer.clone()), kind)
        };
        assert_eq!(
            crate::kernel::api::canonicalize_atomic_loads(&load(LoadKind::Bits64)),
            old_word(&bits)
        );
        assert_ne!(
            crate::kernel::api::canonicalize_atomic_loads(&load(LoadKind::Int32)),
            old_word(&bits)
        );
        let overwritten = intern_memory(
            memory
                .as_ref()
                .clone()
                .without_possible_aliasing_cells(
                    &pointer.offset_by_bytes(4),
                    4,
                    &PureFactContext::new(),
                )
                .store(
                    pointer.offset_by_bytes(4),
                    crate::kernel::test_terms::int32_literal_value(0),
                ),
        );
        let changed = OldMachineTerm::read_named(
            ProgramPoint::at(&overwritten),
            Box::new(pointer.clone()),
            LoadKind::Bits64,
        );
        assert!(
            !crate::kernel::memory_history::wide_loads_have_same_canonical_value(
                &changed,
                &load(LoadKind::Bits64),
            )
        );
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/tests/wide_scalar_tests.rs");
}
