use super::*;
use crate::kernel::program_expression::{pointer_value, typed_load};

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/functions/resource_argument_point_tests.rs");
}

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
    // Setting unchanged memory writes nothing and keeps the point, so reach
    // a later point the way a contract call's exit does: at a new point with
    // the same memory.
    let mut later = entry.clone();
    later.complete_staged_memory_at_new_point();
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

fn abstract_access(
    state: &ExecutionState,
    pointer: &Address,
    value_type: ProgramType,
) -> Proposition {
    Proposition::MemoryReadDefined {
        at: state.observation_point_id(),
        point: state.memory_point(),
        memory: state.memory().clone(),
        pointer: pointer.clone(),
        value_type,
    }
}

fn abstract_parameter(name: &str) -> ProgramType {
    let ty = crate::kernel::AlgebraicType::parameter(name.into());
    ProgramType::Parameter(crate::kernel::TypeParameterName::of(&ty))
}

#[test]
fn computed_observations_need_the_whole_object_at_the_recorded_point() {
    let _session = crate::kernel::VerificationSession::enter();
    let x = Address::symbolic(Variable(925_901));
    let y = Address::symbolic(Variable(925_902));
    let t = abstract_parameter("T");
    let range = MemoryRange::access(x.clone(), t);
    let empty = ExecutionState::new().with_memory(SymbolicMemory::new());
    let entry = ExecutionState::at_state(&empty).with_resource_context(
        ResourceContext::new().unchecked_with_fact(ResourceFact::view_memory(range.clone())),
    );
    let mut later = empty.clone();
    later.complete_staged_memory_at_new_point();
    let current = ExecutionState::at_state(&later).with_resource_context(
        ResourceContext::new().unchecked_with_fact(ResourceFact::own_memory(range)),
    );
    let at_entry = abstract_access(&entry, &x, t);
    let at_exit = abstract_access(&current, &x, t);
    let permitted = |entry: &ExecutionState, frame: &ExecutionState, goal: &Proposition| {
        argument_reads_abstract_object(entry, frame, goal, &PureFactContext::new())
    };
    assert!(permitted(&entry, &later, &at_entry));
    assert!(permitted(&empty, &current, &at_exit));
    assert_eq!(entry.memory(), current.memory());
    assert!(!permitted(&empty, &current, &at_entry));
    assert!(!permitted(&entry, &later, &at_exit));
    // A standalone initialized-bytes requirement is independent of the
    // authority to observe a complete object at a named program point.
    let mut unwritten = at_entry.clone();
    let Proposition::MemoryReadDefined { at, .. } = &mut unwritten else {
        unreachable!()
    };
    *at = None;
    assert!(!permitted(&entry, &later, &unwritten));
    assert!(!permitted(&entry, &later, &abstract_access(&entry, &y, t)));
    assert!(!permitted(
        &entry,
        &later,
        &abstract_access(&entry, &x, abstract_parameter("U"))
    ));
    assert!(!permitted(
        &entry,
        &later,
        &abstract_access(&entry, &x, ProgramType::Int32)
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
    let arguments = [crate::kernel::SpecExpression::ProgramExpression(
        typed_load(pointer_value(target.clone()), ProgramType::Int32),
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
            let Some(ProgramValue::Int32(word)) =
                arguments.program_value(0).map(ExecutionValue::into_native)
            else {
                panic!("selected field read");
            };
            let (point, address, kind) = word
                .operand_view()
                .written_read_parts()
                .expect("selected field read");
            assert_eq!(kind, LoadKind::Int32);
            assert_eq!(point.is_exact_read(), exact);
            assert_eq!(address, &source);
        }
    }
}
