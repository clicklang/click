use super::*;
use crate::kernel::test_terms::int32_literal_value;
use crate::kernel::test_terms::int32_value;
use crate::kernel::{
    AggregateField, AggregateLayout, program_function, program_function_entry_state,
    program_parameter_with_aggregate_layout, program_return, program_void_value,
};

fn aggregate_entry(count: u32) -> (ExecutionState, ProgramValueBindings) {
    let source = Address::new("local:caller_packet".into(), AddressOffset::constant(0));
    let layout = AggregateLayout::new(
        8,
        8,
        vec![AggregateField::new("data", 0, ProgramType::Int32Pointer)],
    );
    let value = ProgramValue::pointer(source.clone());
    let values = (0..count)
        .map(|index| (format!("input_{index}"), value.clone()))
        .collect::<ProgramValueBindings>();
    let function = program_function(
        ProgramType::Void,
        "aggregate_binding",
        values
            .keys()
            .map(|name| {
                program_parameter_with_aggregate_layout(
                    name,
                    ProgramType::VoidPointer,
                    layout.clone(),
                )
            })
            .collect(),
        program_return(program_void_value()),
    );
    let caller =
        ExecutionState::new().with_memory(SymbolicMemory::new().with_block(source.base.clone(), 8));
    let arguments = values
        .values()
        .cloned()
        .map(ProgramExpression::value)
        .collect::<Vec<_>>();
    (
        program_function_entry_state(&caller, &function, &arguments).unwrap(),
        values,
    )
}

fn assert_selected_copy(
    selected: &FixedStateLowering,
    values: &ProgramValueBindings,
    current: &ExecutionState,
) {
    for name in ["input_0", "input_1"] {
        // `old(p)` names the input object the caller passed, never the
        // body's copy that the entry state holds.
        assert_eq!(
            selected.entry_values.get(name),
            values.get(name),
            "entry of {name} read the body's copy, not the caller's argument"
        );
        assert_eq!(
            selected
                .lowering_state
                .locals()
                .aggregate_object_pointer(name),
            current.locals().aggregate_object_pointer(name),
            "current copy of {name} was replaced by the caller argument"
        );
    }
}

#[test]
fn proof_lowering_reads_the_argument_at_entry_and_its_copy_now() {
    let _session = crate::kernel::VerificationSession::enter();
    let (entry, values) = aggregate_entry(2);
    // Rebinding creates a different callee frame. The current state keeps
    // its own copy; the entry reads the argument, not either frame.
    let source = values.values().next().unwrap().clone();
    let function = program_function(
        ProgramType::Void,
        "nested",
        ["input_0", "input_1"]
            .into_iter()
            .map(|name| {
                program_parameter_with_aggregate_layout(
                    name,
                    ProgramType::VoidPointer,
                    entry.locals().aggregate_layout(name).unwrap().clone(),
                )
            })
            .collect(),
        program_return(program_void_value()),
    );
    let current = program_function_entry_state(
        &entry,
        &function,
        &[
            ProgramExpression::value(source.clone()),
            ProgramExpression::value(source),
        ],
    )
    .unwrap();
    assert_ne!(
        entry.locals().aggregate_object_pointer("input_0"),
        current.locals().aggregate_object_pointer("input_0")
    );
    let arrays = ClickArrayRefs::new();
    let environment = ContractEnvironment::new(&values, &arrays);
    for preserve_places in [false, true] {
        let selected = FixedStateLowering::for_names(
            values.keys().cloned().map(Into::into).collect(),
            environment,
            &entry,
            &current,
            None,
            preserve_places,
        );
        assert_selected_copy(&selected, &values, &current);
    }
    let selected = FixedStateLowering::new(environment, &entry, &current, None);
    assert_selected_copy(&selected, &values, &current);
}

#[test]
fn retired_aggregate_copy_uses_the_contract_argument_image() {
    let _session = crate::kernel::VerificationSession::enter();
    let (entry, values) = aggregate_entry(1);
    let retired = entry.clone().with_memory(SymbolicMemory::new());
    let arrays = ClickArrayRefs::new();
    let environment = ContractEnvironment::new(&values, &arrays);
    let selected = FixedStateLowering::for_names(
        values.keys().cloned().map(Into::into).collect(),
        environment,
        &entry,
        &retired,
        None,
        false,
    );
    assert_eq!(selected.entry_values.get("input_0"), values.get("input_0"));
    assert_eq!(
        selected
            .lowering_state
            .locals()
            .get_native("input_0")
            .as_deref(),
        values.get("input_0")
    );
    assert_eq!(
        selected.current_values.get("input_0"),
        values.get("input_0")
    );
    assert_eq!(selected.lowering_state.memory(), retired.memory());
}

#[test]
fn returned_proof_uses_argument_image_even_with_retained_private_storage() {
    let _session = crate::kernel::VerificationSession::enter();
    let (entry, values) = aggregate_entry(1);
    let arrays = ClickArrayRefs::new();
    for result in [ProgramValue::Void, int32_literal_value(0)] {
        let selected = FixedStateLowering::for_names(
            values.keys().cloned().map(Into::into).collect(),
            ContractEnvironment::new(&values, &arrays),
            &entry,
            &entry,
            Some(FixedStateResult::Native(&result)),
            false,
        );
        assert_eq!(selected.entry_values.get("input_0"), values.get("input_0"));
        assert_eq!(
            selected.current_values.get("input_0"),
            values.get("input_0")
        );
        assert_eq!(selected.lowering_state.memory(), entry.memory());
    }
}

#[cfg(test)]
mod scaling_tests {
    include!(
        "../../../../scaling_tests/surface/proof/fixed_state_proofs/have_proofs/aggregate_binding_tests.rs"
    );
}
