use super::*;

#[test]
fn specification_subtraction_widens_coordinates_and_retains_pointer_provenance() {
    use crate::kernel::test_terms::int32_pointer;

    let external = |variable| {
        Address::new(
            AddressBase::ExternalArgument,
            crate::kernel::test_terms::int32_var_offset(Variable(variable), 4),
        )
    };
    let left = external(32_000);
    let right = external(32_001);
    let state = ExecutionState::new()
        .with_local("left", int32_pointer(left.clone()))
        .with_local("right", int32_pointer(right.clone()));
    let expression = SpecExpression::Subtract(
        Box::new(SpecExpression::ProgramExpression(
            crate::kernel::program_expression::variable("right"),
        )),
        Box::new(SpecExpression::ProgramExpression(
            crate::kernel::program_expression::variable("left"),
        )),
    );

    let paths = evaluate_spec_expression_paths_with_loop_entry_in(
        &state,
        &expression,
        None,
        &PureFactContext::new(),
        &mut SpecEvaluation::logical(&mut ExecutionBudget::default()),
    )
    .expect("pointer subtraction should stay within its specification budget");
    assert_eq!(paths.len(), 1);
    let widened = |id| {
        crate::kernel::test_terms::legacy_cast(
            crate::kernel::MachineCastSpelling::Int64From32,
            crate::kernel::test_terms::int32_var(Variable(id)),
        )
    };
    let difference = KernelTerm::machine_binary_shared(
        MachineIntegerType::Int64,
        MachineBinaryOp::Subtract,
        [widened(32_001), widened(32_000)],
    );
    assert_eq!(
        paths[0].value.clone().into_native(),
        ProgramValue::Int64(crate::kernel::RetainedInt64::from_exact_root(&difference).unwrap())
    );
    assert!(paths[0].facts.contains(&ExecutionPureFact::condition(
        pointer_object_is_null_condition(&right),
        false,
    )));
    assert!(paths[0].facts.contains(&ExecutionPureFact::condition(
        pointer_object_is_null_condition(&left),
        false,
    )));
    // The precondition is one `same_allocation(right, left)` fact, which
    // raises as written (`design/pointer-model.md`).
    assert!(paths[0].facts.iter().any(|fact| {
        crate::kernel::assumptions::same_allocation_pointers(fact.proposition())
            .is_some_and(|(r, l)| r.address() == &right && l.address() == &left)
    }));
}
