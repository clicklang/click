use super::*;
use crate::kernel::{KernelMatch, KernelMatchArm, KernelTermExport, KernelTermImport};

fn symbolic_heap_argument(format: MachineIntegerType, depth: usize) -> KernelTerm {
    let ty = KernelType::Program(format.program_type());
    let scrutinee = KernelTermImport::default().algebraic(&KernelMatch::test_scrutinee(vec![]));
    let mut body = KernelTerm::variable(ty.clone(), Variable(996_017));
    for _ in 0..depth {
        body =
            KernelTerm::machine_binary_shared(format, MachineBinaryOp::Add, [body.clone(), body]);
    }
    KernelMatch::new(
        ty,
        scrutinee,
        vec![(
            KernelMatchArm {
                variant: "Arm".into(),
                bindings: vec![],
                binding_names: BindingNames::default(),
            },
            body,
        )],
    )
    .unwrap()
    .into_term()
}

#[test]
fn unsigned_match_lower_bounds_file_facts_without_written_arms() {
    for (carrier, format, minimum) in [
        (
            MachineIntegerType::Int32,
            MachineIntegerType::UInt32,
            OldMachineTerm::constant(7),
        ),
        (
            MachineIntegerType::UInt64,
            MachineIntegerType::UInt64,
            OldMachineTerm::uint64_constant(7),
        ),
    ] {
        let _session = crate::kernel::VerificationSession::enter();
        let word = symbolic_heap_argument(carrier, 4);
        for (relation, value) in [
            (CompareRelation::LessEqual, true),
            (CompareRelation::GreaterThan, false),
        ] {
            let condition = StoredConditionTerm::machine_compare_views(
                format,
                relation,
                [
                    MachineOperandView::Old(&minimum),
                    MachineOperandView::Shared(&word),
                ],
            );
            let exports = KernelTermExport::machine_export_count();
            let outputs = KernelMatch::scalar_output_count();
            let facts = PureFactContext::new().assume_condition_field(condition.clone(), value);
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert_eq!(KernelMatch::scalar_output_count(), outputs);
            assert_eq!(
                facts.decide_boolean_operand(condition.producer_view()),
                Some(value)
            );
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert_eq!(KernelMatch::scalar_output_count(), outputs);
        }
    }
}

#[test]
fn heap_object_extent_checks_keep_machine_match_bytes() {
    for (carrier, comparison_format) in [
        (MachineIntegerType::Int32, MachineIntegerType::UInt32),
        (MachineIntegerType::UInt64, MachineIntegerType::UInt64),
    ] {
        let _session = crate::kernel::VerificationSession::enter();
        let word = symbolic_heap_argument(carrier, 4);
        let size = AllocationSize::from_value(ExecutionValue::Shared(word)).unwrap();
        let exports = KernelTermExport::machine_export_count();
        let outputs = KernelMatch::scalar_output_count();
        let condition = size.contains_at_least(7);
        let (format, relation, [minimum, bytes]) = condition.producer_view().comparison().unwrap();
        assert_eq!(
            (format, relation),
            (comparison_format, CompareRelation::LessEqual)
        );
        assert_eq!(minimum.written_literal_bits(), Some((carrier, 7)));
        assert!(
            matches!(bytes, MachineOperandView::Shared(root) if matches!(root.node(), KernelTermNode::Match(_)))
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(KernelMatch::scalar_output_count(), outputs);

        let facts = PureFactContext::new();
        assert_eq!(
            facts.decide_boolean_operand(condition.producer_view()),
            None
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(KernelMatch::scalar_output_count(), outputs);
        let facts = facts.assume_condition_field(condition.clone(), true);
        assert_eq!(
            facts.decide_boolean_operand(condition.producer_view()),
            Some(true)
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(KernelMatch::scalar_output_count(), outputs);

        let written = size.stored_bytes().old_form().clone();
        let legacy = match carrier {
            MachineIntegerType::Int32 => {
                StoredConditionTerm::unsigned_less_equal(OldMachineTerm::constant(7), written)
            }
            MachineIntegerType::UInt64 => {
                StoredConditionTerm::uint64_less_equal(OldMachineTerm::uint64_constant(7), written)
            }
            _ => unreachable!("heap byte count carrier"),
        };
        assert_eq!(condition, legacy);
    }
}

#[test]
fn heap_pointer_arguments_refuse_a_symbolic_match_without_exporting_its_arms() {
    for depth in [1, 4, 16] {
        let _session = crate::kernel::VerificationSession::enter();
        let match_value =
            ExecutionValue::Shared(symbolic_heap_argument(MachineIntegerType::Int32, depth));
        let expression = ProgramExpression::value(match_value);
        let size = ProgramExpression::value(crate::kernel::test_terms::int32_literal_value(4));
        let state = ExecutionState::new();
        let facts = PureFactContext::new();
        let exports = KernelTermExport::machine_export_count();
        let outputs = KernelMatch::scalar_output_count();
        for paths in [
            execute_program_heap_free_paths(
                &state,
                &expression,
                &facts,
                &mut ExecutionBudget::for_new_execution(),
            ),
            execute_program_realloc_result_paths(
                &state,
                Some(ProgramType::UInt8Pointer),
                &[expression, size],
                &facts,
                &mut ExecutionBudget::for_new_execution(),
            ),
        ] {
            let paths = paths.unwrap();
            assert_eq!(paths.len(), 1);
            assert!(matches!(
                paths[0].outcome,
                StatementOutcome::RuntimeError(RuntimeError::TypeMismatch)
            ));
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(KernelMatch::scalar_output_count(), outputs);
    }
}

#[test]
fn heap_allocation_and_realloc_refuse_a_wide_match_without_exporting_its_arms() {
    for format in [MachineIntegerType::Int128, MachineIntegerType::UInt128] {
        for depth in [1, 4, 16] {
            let _session = crate::kernel::VerificationSession::enter();
            let expression = ProgramExpression::value(ExecutionValue::Shared(
                symbolic_heap_argument(format, depth),
            ));
            let exports = KernelTermExport::machine_export_count();
            let outputs = KernelMatch::scalar_output_count();
            let target = ProgramType::UInt8Pointer;
            let base = Address::symbolic(Variable(996_019));
            let memory = SymbolicMemory::new()
                .with_heap_allocation_claim(base.clone(), AllocationSize::int32(4))
                .unwrap();
            let state = ExecutionState::new().with_memory(memory);
            let old = ProgramExpression::value(ProgramValue::typed_pointer(base, target));
            let facts = PureFactContext::new();
            for paths in [
                execute_program_heap_allocate_to_paths(
                    &state,
                    AllocationDestination::Value(target),
                    &expression,
                    false,
                    None,
                    false,
                    &facts,
                    &mut ExecutionBudget::for_new_execution(),
                ),
                execute_program_realloc_result_paths(
                    &state,
                    Some(target),
                    &[old, expression],
                    &facts,
                    &mut ExecutionBudget::for_new_execution(),
                ),
            ] {
                let paths = paths.unwrap();
                assert_eq!(paths.len(), 1);
                assert!(matches!(
                    paths[0].outcome,
                    StatementOutcome::RuntimeError(RuntimeError::TypeMismatch)
                ));
            }
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            assert_eq!(KernelMatch::scalar_output_count(), outputs);
        }
    }
}

#[test]
fn heap_size_keeps_its_written_match_when_an_exact_fact_is_available() {
    let _session = crate::kernel::VerificationSession::enter();
    let format = MachineIntegerType::UInt64;
    let ty = KernelType::Program(format.program_type());
    let scrutinee = KernelTermImport::default().algebraic(&KernelMatch::test_scrutinee(vec![]));
    let body = KernelTerm::variable(ty.clone(), Variable(996_018));
    let size = KernelMatch::new(
        ty,
        scrutinee,
        vec![(
            KernelMatchArm {
                variant: "Arm".into(),
                bindings: vec![],
                binding_names: BindingNames::default(),
            },
            body,
        )],
    )
    .unwrap()
    .into_term();
    let bytes = KernelTerm::written_machine_literal(format, 12);
    let condition = StoredConditionTerm::machine_compare_views(
        format,
        CompareRelation::Equal,
        [&size, &bytes].map(MachineOperandView::Shared),
    );
    let assumptions = PureFactContext::new().assume_condition_field(condition, true);
    let exports = KernelTermExport::machine_export_count();
    let outputs = KernelMatch::scalar_output_count();
    let request = requested_allocation_input(ExecutionValue::Shared(size.clone())).unwrap();
    assert_eq!(request.amount.kind(), AllocationSizeKind::UInt64);
    assert_eq!(request.constant_bytes(), None);
    assert!(matches!(
        request.amount.byte_operand(),
        MachineOperandView::Shared(root) if root == &size
    ));
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    assert_eq!(KernelMatch::scalar_output_count(), outputs);
    assert!(allocation_size_validity_refusal(&request, 1, false, &assumptions).is_none());
}

#[test]
fn symbolic_wide_allocation_keeps_its_registered_read_when_scaled() {
    use crate::kernel::WrittenMachineRead;

    let _session = crate::kernel::VerificationSession::enter();
    let point = ProgramPoint::starting_at(&SymbolicMemory::new()).for_exact_read();
    let address = Address::symbolic(Variable(996_019));
    let format = MachineIntegerType::UInt64;
    let kind = LoadKind::of_type(format.program_type()).unwrap();
    let read = WrittenMachineRead::named(point, Box::new(address), kind);
    let term = KernelTerm::from_owned_machine_read(format, read.clone());
    let exports = KernelTermExport::machine_export_count();

    let request = requested_allocation_input(ExecutionValue::Shared(term)).unwrap();
    assert_eq!(request.constant_bytes(), None);
    let scaled = request.scaled(4).into_allocation_size();
    let Some((MachineIntegerType::UInt64, MachineBinaryOp::Multiply, [count, width])) =
        scaled.byte_operand().binary()
    else {
        panic!("expected the selected count multiplied by the element width");
    };
    assert_eq!(count.written_read_parts(), Some(read.written_read_parts()));
    let MachineOperandView::Shared(root) = count else {
        panic!("expected a retained count");
    };
    assert_eq!(
        root.held_written_machine_read()
            .unwrap()
            .borrowed_identity(),
        read.borrowed_identity()
    );
    assert_eq!(width.uint64_constant(), Some(4));
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

#[test]
fn heap_sizes_refuse_unbounded_word_matches_without_assembling_their_arms() {
    for format in [MachineIntegerType::Int32, MachineIntegerType::UInt32] {
        for depth in [1, 4, 16] {
            let _session = crate::kernel::VerificationSession::enter();
            let word = ProgramExpression::value(ExecutionValue::Shared(symbolic_heap_argument(
                format, depth,
            )));
            let count = ProgramExpression::Multiply(
                Box::new(word.clone()),
                Box::new(ProgramExpression::value(int32(4))),
            );
            let before = (
                KernelTermExport::machine_export_count(),
                KernelMatch::scalar_output_count(),
            );
            for (expression, zeroed) in [(&word, false), (&count, true)] {
                let paths = execute_program_heap_allocate_to_paths(
                    &ExecutionState::new(),
                    AllocationDestination::Value(ProgramType::UInt8Pointer),
                    expression,
                    zeroed,
                    None,
                    false,
                    &PureFactContext::new(),
                    &mut ExecutionBudget::for_new_execution(),
                )
                .unwrap();
                assert!(matches!(
                    paths.as_slice(),
                    [StatementExecutionPath {
                        outcome: StatementOutcome::RuntimeError(RuntimeError::TypeMismatch),
                        ..
                    }]
                ));
            }
            assert_eq!(
                (
                    KernelTermExport::machine_export_count(),
                    KernelMatch::scalar_output_count(),
                ),
                before
            );
        }
    }
}
