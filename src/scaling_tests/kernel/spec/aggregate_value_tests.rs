// Scaling tests of `src/kernel/spec.rs` (module `aggregate_value_tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

#[test]
fn logical_fields_are_bounded_and_do_not_grant_pointer_access() {
    use crate::kernel::{AggregateField, AggregateLayout};
    let slot = Address::new("local:frame:0:input".into(), AddressOffset::constant(0));
    let layout = AggregateLayout::new(
        4,
        4,
        vec![AggregateField::new("value", 0, ProgramType::Int32)],
    );
    let projection = SpecExpression::AggregateFieldValue {
        parameter: "input".into(),
        pointer: Box::new(SpecExpression::ProgramExpression(
            ProgramExpression::Variable(("input".to_string()).into()),
        )),
        value_type: ProgramType::Int32,
    };
    let mut samples = Vec::new();
    for size in [8, 32, 128] {
        let mut entry = ExecutionState::new().with_memory(
            SymbolicMemory::new()
                .with_block(slot.base.clone(), 4)
                .store(slot.clone(), int32(7)),
        );
        entry
            .locals
            .set_aggregate_object_at("input".to_string(), layout.clone(), slot.clone());
        for i in 0..size {
            entry = entry.with_local(format!("unrelated_{i}"), int32(i));
        }
        let state = entry
            .clone()
            .with_memory(entry.memory().clone().without_local_block(&slot.base));
        let evaluate = |expression: &SpecExpression| {
            evaluate_spec_expression_paths_with_loop_entry_in(
                &state,
                expression,
                Some(&entry),
                &PureFactContext::new(),
                &mut SpecEvaluation::logical(&mut ExecutionBudget::beside_live_state()),
            )
            .unwrap()
        };
        // The read names its version through a load variable whose naming is
        // cached by term; warm it so each size measures the same lookup.
        evaluate(&projection);
        let (values, work) =
            crate::instrumentation::measure_deterministic_work(|| evaluate(&projection));
        assert_eq!(values.len(), 1);
        let resolved =
            crate::kernel::eval::read_over_write_execution_value(values[0].value.clone());
        assert_eq!(resolved.program_type(), ProgramType::Int32);
        assert_eq!(
            resolved.written_machine().unwrap().1.written_literal_bits(),
            Some((crate::kernel::MachineIntegerType::Int32, 7))
        );
        assert!(values[0].obligations.is_empty());
        samples.push(work);
        let ordinary = SpecExpression::MemoryLoad {
            point: SpecPoint::Current,
            pointer: Box::new(SpecExpression::value(ProgramValue::pointer(slot.clone()))),
            value_type: ProgramType::Int32,
            exact: false,
        };
        let paths = evaluate(&ordinary);
        assert_eq!(paths.len(), 1);
        assert!(paths[0].obligations.is_empty());
        assert!(!PureFactContext::new().proves_memory_read_defined(
            state.memory(),
            &Default::default(),
            &slot,
            ProgramType::Int32,
        ));
        let forged = SpecExpression::AggregateFieldValue {
            parameter: "input".into(),
            pointer: Box::new(SpecExpression::value(ProgramValue::pointer(slot.clone()))),
            value_type: ProgramType::Int32,
        };
        assert!(evaluate(&forged).is_empty());
    }
    assert!(samples[0] > 0);
    assert!(
        samples.iter().all(|work| *work == samples[0]),
        "{samples:?}"
    );
}
