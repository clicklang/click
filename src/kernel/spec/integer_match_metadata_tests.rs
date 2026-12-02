use super::*;

fn schema(fields: Vec<AlgebraicValueType>) -> AlgebraicVariantType {
    AlgebraicVariantType {
        name: "Case".into(),
        fields,
    }
}

fn arm(
    binding_types: Vec<AlgebraicValueType>,
    binding_variables: Vec<Option<Variable>>,
) -> SpecIntegerMatchArm {
    SpecIntegerMatchArm {
        variant: "Case".into(),
        bindings: (0..binding_types.len())
            .map(|index| format!("binding{index}").into())
            .collect(),
        binding_types,
        binding_variables,
        body: Box::new(SpecIntegerExpression::Term(IntegerTerm::constant_i64(0))),
    }
}

#[test]
fn integer_match_metadata_rejects_missing_integer_identity() {
    let integer = AlgebraicValueType::Integer;
    assert!(!spec_integer_match_arm_is_well_formed(
        &schema(vec![integer.clone()]),
        &arm(vec![integer], vec![None]),
    ));
}

#[test]
fn integer_match_metadata_rejects_program_identity_and_schema_mismatch() {
    let integer = AlgebraicValueType::Integer;
    let c = AlgebraicValueType::Program(ProgramType::Int32);
    assert!(!spec_integer_match_arm_is_well_formed(
        &schema(vec![c.clone()]),
        &arm(vec![c.clone()], vec![Some(Variable(1))]),
    ));
    assert!(!spec_integer_match_arm_is_well_formed(
        &schema(vec![integer.clone()]),
        &arm(vec![c], vec![None]),
    ));
}

#[test]
fn integer_match_metadata_rejects_duplicate_integer_identities() {
    let integer = AlgebraicValueType::Integer;
    assert!(!spec_integer_match_arm_is_well_formed(
        &schema(vec![integer.clone(), integer.clone()]),
        &arm(
            vec![integer.clone(), integer],
            vec![Some(Variable(7)), Some(Variable(7))],
        ),
    ));
}

/// The arm body reaches the binder-elimination rewrite without the match
/// that bound it, so a free variable sharing the binder's identity is
/// indistinguishable from the binder itself. The rewrite therefore
/// substitutes only match-binder identities, whose origin nothing free can
/// carry.
#[test]
fn binder_elimination_refuses_an_execution_identity_as_a_binder() {
    let havocked = Variable(ExecutionBudget::KERNEL_VARIABLE_BASE);
    assert_eq!(
        rewrite_integer_match_typed_fields(
            IntegerTerm::var(havocked),
            &[AlgebraicValue::Integer(IntegerTerm::var(havocked))],
            &[AlgebraicValue::Integer(IntegerTerm::constant_i64(7))],
        ),
        None,
        "a loop-havocked local's identity is not a binder, and rewriting \
             the body under it would capture the local"
    );
}

/// A genuine binder is eliminated, and a free identity beside it in the
/// same body is left exactly as it was.
#[test]
fn binder_elimination_leaves_a_free_identity_alone() {
    let binder = Variable::match_binder(0);
    let havocked = Variable(ExecutionBudget::KERNEL_VARIABLE_BASE);
    let field = IntegerTerm::constant_i64(7);
    assert_eq!(
        rewrite_integer_match_typed_fields(
            IntegerTerm::add(IntegerTerm::var(binder), IntegerTerm::var(havocked)),
            &[AlgebraicValue::Integer(IntegerTerm::var(binder))],
            &[AlgebraicValue::Integer(field.clone())],
        ),
        Some(IntegerTerm::add(field, IntegerTerm::var(havocked))),
    );
}

#[test]
fn wide_match_binder_substitution_preserves_signed_and_unsigned_fields() {
    let _session = crate::kernel::VerificationSession::enter();
    let binder = Variable::match_binder(0);
    for (format, other) in [
        (MachineIntegerType::Int128, MachineIntegerType::UInt128),
        (MachineIntegerType::UInt128, MachineIntegerType::Int128),
    ] {
        let arm = KernelMatchArm {
            variant: "Case".into(),
            bindings: vec![KernelTerm::variable(
                KernelType::Program(format.program_type()),
                binder,
            )],
            binding_names: Default::default(),
        };
        let bindings = arm
            .export_bindings(&mut KernelTermExport::default())
            .unwrap();
        let variable = OldMachineTerm::var(binder);
        assert_eq!(
            bindings,
            [AlgebraicValue::Program(
                ProgramValue::from_bitvector_term(format.program_type(), variable.clone()).unwrap()
            )]
        );
        let body = IntegerTerm::from_machine(format, variable).unwrap();
        let field = |ty: MachineIntegerType| {
            let word = OldMachineTerm::literal_word(ty, 1u128 << 127);
            AlgebraicValue::Program(
                ProgramValue::from_bitvector_term(ty.program_type(), word).unwrap(),
            )
        };
        let high_bit = num_bigint::BigInt::from(1u8) << 127u32;
        let expected = if format == MachineIntegerType::Int128 {
            -high_bit
        } else {
            high_bit
        };
        assert_eq!(
            rewrite_integer_match_typed_fields(body.clone(), &bindings, &[field(format)]),
            Some(IntegerTerm::constant(expected)),
        );
        assert!(rewrite_integer_match_typed_fields(body, &bindings, &[field(other)]).is_none());
    }
}
