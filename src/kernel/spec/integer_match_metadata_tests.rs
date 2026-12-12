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
        body: Box::new(SpecIntegerExpression::Term(
            IntegerTerm::constant_i64(0).into(),
        )),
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
