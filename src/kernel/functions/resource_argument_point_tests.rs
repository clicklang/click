use super::*;
use crate::kernel::program_expression::{pointer_value, typed_load};

#[test]
fn entry_arguments_use_the_frame_at_the_entry_point() {
    let _session = crate::kernel::VerificationSession::enter();
    let entry = ExecutionState::new().with_memory(SymbolicMemory::new());
    let frame = ExecutionState::at_state(&entry).with_local("frame_binding", int32(7));
    assert!(entry.program_point_id().is_some());
    assert_eq!(entry.program_point_id(), frame.program_point_id());
    assert!(std::ptr::eq(
        declared_resource_argument_state(&entry, &frame, ResourceStateSource::Entry),
        &frame,
    ));
}

#[test]
fn equal_memory_at_a_later_point_does_not_supply_entry_arguments() {
    let _session = crate::kernel::VerificationSession::enter();
    let entry = ExecutionState::new().with_memory(SymbolicMemory::new());
    let later = entry.clone().with_memory(entry.memory().clone());
    assert_eq!(entry.memory(), later.memory());
    assert_ne!(entry.program_point_id(), later.program_point_id());
    assert!(std::ptr::eq(
        declared_resource_argument_state(&entry, &later, ResourceStateSource::Entry),
        &entry,
    ));
    for source in [ResourceStateSource::Current, ResourceStateSource::Post] {
        assert!(std::ptr::eq(
            declared_resource_argument_state(&entry, &later, source),
            &later,
        ));
    }
}

#[test]
fn missing_point_ids_do_not_identify_independent_states() {
    let entry = ExecutionState::new();
    let other = ExecutionState::new();
    assert!(entry.program_point_id().is_none());
    assert!(other.program_point_id().is_none());
    assert!(std::ptr::eq(
        declared_resource_argument_state(&entry, &other, ResourceStateSource::Entry),
        &entry,
    ));
    assert!(std::ptr::eq(
        declared_resource_argument_state(&entry, &entry, ResourceStateSource::Entry),
        &entry,
    ));
}

#[test]
fn selected_resource_load_raises_the_value_from_its_own_branch() {
    let _session = crate::kernel::VerificationSession::enter();
    let entry = ExecutionState::new().begin_function_entry_memory();
    let point = entry.program_point();
    let source = Address::symbolic(Variable(998_971));
    let target = Address::symbolic(Variable(998_972));
    let other = Address::symbolic(Variable(998_973));
    let arguments = [typed_load(
        pointer_value(target.clone()),
        ProgramType::Int32,
    )];
    let key = (target, ProgramType::Int32);
    for exact_first in [false, true] {
        let [first, second] = [exact_first, !exact_first].map(|exact| {
            let point = if exact {
                point.clone().for_exact_read()
            } else {
                point.clone().for_indexed_cell_read()
            };
            let root = crate::kernel::KernelTerm::shared_scalar_read_descriptor(
                MachineIntegerType::Int32,
                &point,
                source.shared(),
                LoadKind::Int32,
            );
            StoredExecutionValue::from(ExecutionValue::Shared(root))
        });
        assert_eq!(first, second);
        let first_branch = SelectedResourceLoadValues::from([(key.clone(), first)]);
        let mut second_branch = first_branch.clone();
        second_branch.insert(key.clone(), second);
        second_branch.insert((other.clone(), ProgramType::Int32), int32(9).into());
        for (loads, exact) in [(&second_branch, !exact_first), (&first_branch, exact_first)] {
            let fact = evaluate_function_declared_resource_spec(
                &entry,
                &entry,
                ResourceAccessMode::Own,
                ResourceFamily::Token,
                "field_value",
                &arguments,
                &[ResourceStateSource::Current],
                &[ProgramType::Int32],
                None,
                loads,
                &PureFactContext::new(),
                &mut ExecutionBudget::beside_live_state(),
            )
            .expect("resource argument evaluation")
            .expect("selected field value");
            let Resource::Token { arguments, .. } = fact.resource() else {
                panic!("token resource");
            };
            assert_eq!(arguments.len(), 1);
            let Some(ProgramValue::Int32(OldMachineTerm::MemoryLoad(point, cell, LoadKind::Int32))) =
                arguments.program_value(0).map(ExecutionValue::into_native)
            else {
                panic!("selected field read");
            };
            assert_eq!(point.is_exact_read(), exact);
            assert_eq!(cell.address(), &source);
        }
    }
}
