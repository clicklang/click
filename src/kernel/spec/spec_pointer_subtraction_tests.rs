use super::*;

#[test]
fn specification_subtraction_measures_addresses_and_retains_the_stated_distance() {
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
    let address = |pointer: &Address| {
        KernelTerm::rewritten_integer_address(MachineIntegerType::UInt64, pointer, None)
    };
    let bytes = KernelTerm::int64_from_uint64_bits(crate::kernel::MachineOperandView::Shared(
        &KernelTerm::machine_binary_shared(
            MachineIntegerType::UInt64,
            MachineBinaryOp::Subtract,
            [address(&right), address(&left)],
        ),
    ));
    let difference = KernelTerm::machine_binary_shared(
        MachineIntegerType::Int64,
        MachineBinaryOp::Divide,
        [
            bytes,
            KernelTerm::machine_word(MachineIntegerType::Int64, 4),
        ],
    );
    assert_eq!(
        paths[0].value.clone().into_native(),
        ProgramValue::Int64(crate::kernel::RetainedInt64::from_exact_root(&difference).unwrap())
    );
    assert!(paths[0].facts.iter().any(|fact| {
        *fact.proposition()
            == Proposition::condition_is(pointer_object_is_null_condition(&right), false)
    }));
    assert!(paths[0].facts.iter().any(|fact| {
        *fact.proposition()
            == Proposition::condition_is(pointer_object_is_null_condition(&left), false)
    }));
    // The precondition is one `defined(right - left)` fact, which raises as
    // written and holds in this direction only.
    let stated = |a: &Address, b: &Address| {
        paths[0].facts.iter().any(|fact| {
            crate::kernel::assumptions::pointer_distance_pointers(fact.proposition())
                .is_some_and(|(l, r)| l.address() == a && r.address() == b)
        })
    };
    assert!(stated(&right, &left));
    assert!(!stated(&left, &right));
}
