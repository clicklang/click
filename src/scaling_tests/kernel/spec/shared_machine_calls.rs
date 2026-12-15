use super::*;
use crate::kernel::test_terms as roots;
#[test]
fn common_call_numeric_consumers_keep_growing_arguments_shared() {
    let mut work = Vec::new();
    for size in [16, 64, 256] {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let mut value = call(format, "initial_call");
        let mut execution = ExecutionBudget::new();
        let budget = SpecEvaluation::logical(&mut execution);
        let exports = KernelTermExport::machine_export_count();
        let (_, measured) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..size {
                let observed =
                    SharedMachineIntegerTerm::from_shared(format, value.clone()).unwrap();
                let application = SharedPureApplication::intern_fixture(
                    "nested_call".into(),
                    vec![PureFunctionArgument::SharedMachine(observed)],
                );
                let call = KernelTermImport::default().machine_call(format, &application);
                let widened = cast(&call.clone().into(), ProgramType::Int64).unwrap();
                assert!(
                    MachineOperandView::Shared(&widened)
                        .observe(MachineIntegerType::Int64)
                        .is_some()
                );
                value = apply_values(
                    Some(MachineBinaryOp::Add),
                    &call.clone().into(),
                    &call.into(),
                    &budget,
                )
                .unwrap()
                .value;
            }
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        work.push(measured);
    }
    assert!(
        work[0] > 0 && work[1] <= 5 * work[0] && work[2] <= 5 * work[1],
        "{work:?}"
    );
}

#[test]
fn common_call_borrowing_scales_with_arity_and_reuses_the_reading() {
    let mut work = Vec::new();
    for size in [16, 64, 256] {
        let _session = VerificationSession::enter();
        let application = SharedPureApplication::intern_fixture(
            "many_args".into(),
            (0..size)
                .map(|n| PureFunctionArgument::Integer(IntegerTerm::constant_i64(n).into()))
                .collect(),
        );
        let (root, construction) = crate::instrumentation::measure_deterministic_work(|| {
            KernelTermImport::default().machine_call(MachineIntegerType::Int32, &application)
        });
        let exports = KernelTermExport::machine_export_count();
        let read = || {
            let call = root.captured_machine_application().unwrap();
            (call.name(), call.argument(call.arity() - 1))
        };
        let (first, cold) = crate::instrumentation::measure_deterministic_work(read);
        let (second, warm) = crate::instrumentation::measure_deterministic_work(read);
        assert_eq!(first.0, "many_args");
        assert!(std::ptr::eq(first.1, second.1));
        assert!(std::ptr::eq(
            first.1,
            application.argument(size as usize - 1)
        ));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert_eq!(cold, 0, "the input payload is already produced");
        assert_eq!(warm, 0);
        work.push(construction);
    }
    assert!(
        work[0] > 0 && work[1] <= 5 * work[0] && work[2] <= 5 * work[1],
        "{work:?}"
    );
}

#[test]
fn casting_a_descriptor_only_call_keeps_its_first_read_independent_of_arity() {
    use crate::kernel::LoadKind;

    let mut work = Vec::new();
    for arity in [16, 64, 256] {
        let _session = VerificationSession::enter();
        let source = MachineIntegerType::Int32;
        let destination = MachineIntegerType::Int64;
        let point = ExecutionState::new()
            .begin_function_entry_memory()
            .program_point()
            .for_exact_read();
        let cell = Address::symbolic(Variable(995842));
        let read = roots::shared_machine(
            MachineIntegerType::UInt16,
            roots::read_word(point.clone(), cell.clone(), LoadKind::UInt16),
        );
        let mut arguments = (1..arity)
            .map(|n| PureFunctionArgument::Integer(IntegerTerm::constant_i64(n).into()))
            .collect::<Vec<_>>();
        arguments.push(PureFunctionArgument::SharedMachine(read));
        let name = "cast_observed_call".to_string();
        let original = crate::kernel::SharedPureApplication::intern_carried(
            name,
            arguments,
            crate::kernel::DeclaredResultType::int32(),
        );
        let root = crate::kernel::KernelTermImport::click_call_root(source, &original);
        let value = SharedMachineIntegerTerm::from_shared(source, root.clone()).unwrap();
        let application = value.captured_machine_application().unwrap();
        let exports = KernelTermExport::machine_export_count();
        let (cast, measured) =
            crate::instrumentation::measure_deterministic_work(|| value.cast_operand(destination));
        work.push(measured);
        assert!(!application.has_native_call_output());
        let (_, from, to, MachineOperandView::Shared(operand)) =
            cast.operand_view().cast().unwrap()
        else {
            panic!("retained cast of an observed call");
        };
        assert_eq!((from, to), (source, destination));
        // A Click call operand is its call root, read under its own spelling.
        assert!(
            matches!(operand.node(), KernelTermNode::Call { .. }),
            "call observation root"
        );
        let KernelType::Program(operand_type) = operand.ty() else {
            panic!("call observation type");
        };
        let observation = SharedMachineIntegerTerm::from_shared(
            MachineIntegerType::from_program_type(*operand_type).unwrap(),
            operand.clone(),
        )
        .expect("call observation");
        let call = observation.captured_machine_application().unwrap();
        assert!(std::ptr::eq(call, application));
        let PureFunctionArgument::SharedMachine(selected) = call.argument(call.arity() - 1) else {
            panic!("selected read descriptor");
        };
        assert_eq!(selected.ty(), MachineIntegerType::UInt16);
        let (at, address, kind) = selected.operand_view().written_read_point().unwrap();
        assert!(at.written_read_key() == point.written_read_key());
        assert_eq!((address, kind), (cell, LoadKind::UInt16));
        let numeric = cast
            .operand_view_preserving_casts()
            .observe(destination)
            .unwrap();
        assert_eq!(numeric.value_read(), &IntegerTerm::Machine(value.clone()));
        assert!(!application.has_native_call_output());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        let (spelling, from, to, inner) = cast.operand_view_preserving_casts().cast().unwrap();
        assert_eq!(
            (spelling, from, to),
            (
                crate::kernel::MachineCastSpelling::Int64From32,
                source,
                destination
            )
        );
        assert!(matches!(inner, MachineOperandView::Shared(word) if word == &root));
        assert_eq!(call, &original);
        assert_eq!(
            operand.declared_result(),
            &crate::kernel::DeclaredResultType::int32()
        );
        assert!(!application.has_native_call_output());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
    assert!(work.iter().all(|measured| *measured == work[0]), "{work:?}");
}

#[test]
fn actual_nested_call_production_and_native_handoffs_scale_linearly() {
    let mut samples = Vec::new();
    for size in [16, 64, 256] {
        let _session = VerificationSession::enter();
        let state = ExecutionState::new();
        let mut values = crate::persistent::PersistentMap::default();
        let mut root =
            KernelTerm::variable(KernelType::Program(ProgramType::UInt32), Variable(995831));
        let expression = call_expression(
            MachineIntegerType::UInt32,
            vec![SpecExpression::ProgramExpression(
                ProgramExpression::Variable("x".into()),
            )],
        );
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..size {
                values.insert("x".into(), root.clone());
                let scope = SpecScope {
                    values: Some(&values),
                    ..SpecScope::unbound(&state, None)
                };
                let mut execution = ExecutionBudget::new();
                let mut paths = evaluate_spec_expression_paths_with_algebraic_bindings_in(
                    scope,
                    &expression,
                    &PureFactContext::new(),
                    &mut SpecEvaluation::logical(&mut execution),
                )
                .unwrap();
                assert_eq!(paths.len(), 1);
                let value = paths.pop().unwrap().value;
                let SpecValue::Shared(next) = &value else {
                    panic!("common call result")
                };
                assert_eq!(next.children(), &[root.clone()]);
                let next = next.clone();
                let ProgramValue::UInt32(word) = value.into_native() else {
                    panic!()
                };
                assert_eq!(word.operand_root().id(), next.id());
                assert_eq!(word.operand_root().children()[0].id(), root.id());
                root = next;
            }
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push(work);
    }
    assert!(
        samples[0] > 0 && samples[1] <= 5 * samples[0] && samples[2] <= 5 * samples[1],
        "{samples:?}"
    );
}
