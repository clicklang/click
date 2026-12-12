//! `with_address(p, word)`: the pointer `p` evaluates to, keeping its
//! provenance, bounds, qualifiers and type, at the `uint64` word's address.
use super::*;
use crate::kernel::VerificationSession;

fn value(value: ProgramValue) -> Box<SpecExpression> {
    Box::new(SpecExpression::value(value))
}

fn thin(id: u64) -> Pointer {
    let ProgramValue::Pointer(pointer) =
        crate::kernel::symbolic_call_result(ProgramType::UInt8Pointer, Variable(id))
    else {
        panic!("a pointer value");
    };
    pointer
}

fn word(id: u64) -> RetainedUInt64 {
    RetainedUInt64::from_test_word(OldMachineTerm::var(Variable(id)))
}

fn with_address(pointer: ProgramValue, address: ProgramValue) -> SpecExpression {
    SpecExpression::PointerWithAddress {
        pointer: value(pointer),
        address: value(address),
    }
}

/// The one value `expression` evaluates to, or the runtime error its
/// evaluation dropped.
fn evaluated(expression: &SpecExpression) -> Result<ProgramValue, RuntimeError> {
    let mut execution = ExecutionBudget::new();
    let mut budget = SpecEvaluation::logical(&mut execution);
    let mut paths = evaluate_spec_expression_paths_with_algebraic_bindings_in(
        SpecScope::unbound(&ExecutionState::new(), None),
        expression,
        &PureFactContext::new(),
        &mut budget,
    )
    .unwrap();
    if paths.is_empty() {
        return Err(budget
            .dropped_runtime_error
            .clone()
            .expect("an evaluation with no value drops its error"));
    }
    assert_eq!(paths.len(), 1);
    let path = paths.remove(0);
    assert!(path.obligations.is_empty(), "{:?}", path.obligations);
    Ok(path.value.into_native())
}

#[test]
fn with_address_keeps_the_pointer_at_the_words_integer_address() {
    let _session = VerificationSession::enter();
    let pointer = thin(1_007_600);
    let word = word(1_007_601);
    let Ok(ProgramValue::Pointer(built)) = evaluated(&with_address(
        ProgramValue::Pointer(pointer.clone()),
        ProgramValue::UInt64(word.clone()),
    )) else {
        panic!("a pointer value");
    };
    assert_eq!(built.provenance(), pointer.provenance());
    assert_eq!(built.program_type(), pointer.program_type());
    assert_eq!(
        built.integer_cast_operand(),
        Some(&crate::kernel::RetainedProgramValue::from(
            ProgramValue::UInt64(word.clone())
        ))
    );
    // The C conversion of a recorded pointer word builds the same term.
    let converted = pointer.with_address(
        Address::from_numeric_program_word(&ProgramValue::UInt64(word))
            .expect("a numeric address word"),
    );
    assert_eq!(built, converted);
}

#[test]
fn with_address_keeps_a_direct_address_observation() {
    let _session = VerificationSession::enter();
    let pointer = thin(1_007_602);
    let donor = thin(1_007_603);
    let word = RetainedUInt64::from_pointer_address(&donor);

    assert_eq!(
        evaluated(&with_address(
            ProgramValue::Pointer(pointer.clone()),
            ProgramValue::UInt64(word),
        )),
        Ok(ProgramValue::Pointer(
            pointer.with_address(donor.address().clone())
        ))
    );
}

#[test]
fn with_address_of_the_literal_zero_is_null_and_reads_no_facts() {
    let _session = VerificationSession::enter();
    let pointer = thin(1_007_610);
    let Ok(ProgramValue::Pointer(built)) = evaluated(&with_address(
        ProgramValue::Pointer(pointer.clone()),
        ProgramValue::UInt64(RetainedUInt64::from_test_word(
            OldMachineTerm::uint64_constant(0),
        )),
    )) else {
        panic!("a pointer value");
    };
    assert_eq!(built.address(), &Address::null());
    assert_eq!(built.provenance(), pointer.provenance());
}

#[test]
fn with_address_refuses_a_non_pointer_or_a_non_uint64_word() {
    let _session = VerificationSession::enter();
    let pointer = ProgramValue::Pointer(thin(1_007_620));
    assert_eq!(
        evaluated(&with_address(
            ProgramValue::UInt64(word(1_007_621)),
            ProgramValue::UInt64(word(1_007_622)),
        )),
        Err(RuntimeError::TypeMismatch)
    );
    assert_eq!(
        evaluated(&with_address(pointer, ProgramValue::int32_literal(4))),
        Err(RuntimeError::TypeMismatch)
    );
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/spec/pointer_with_address_tests.rs");
}
