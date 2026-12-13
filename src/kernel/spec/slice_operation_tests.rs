//! The spec operations on slices (`design/rust-slice-values.md`, step
//! 2b-iii-c-i): `s.len()` and `s.as_ptr()` read a wide pointer's components
//! in place, and `slice::from_raw_parts(p, n)` builds one from a thin pointer
//! and a count, owing nothing.
use super::*;
use crate::kernel::VerificationSession;

fn bytes() -> ProgramType {
    ProgramType::SlicePointer(SliceElement::UInt8)
}

fn value(value: ProgramValue) -> Box<SpecExpression> {
    Box::new(SpecExpression::value(value))
}

fn thin(id: u64) -> ProgramValue {
    crate::kernel::symbolic_call_result(ProgramType::UInt8Pointer, Variable(id))
}

fn count(id: u64) -> OldMachineTerm {
    OldMachineTerm::var(Variable(id))
}

fn named_slice(id: u64) -> ProgramValue {
    crate::kernel::symbolic_call_result(bytes(), Variable(id))
}

fn from_raw_parts(data: ProgramValue, count: ProgramValue) -> SpecExpression {
    SpecExpression::SliceFromRawParts {
        data: value(data),
        count: value(count),
    }
}

/// The one value `expression` evaluates to, with the shared producers on,
/// or the runtime error its evaluation dropped.
fn evaluated(expression: &SpecExpression) -> Result<ProgramValue, RuntimeError> {
    evaluated_value(expression).map(SpecValue::into_native)
}

fn evaluated_value(expression: &SpecExpression) -> Result<SpecValue, RuntimeError> {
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
    Ok(path.value)
}

/// `slice::from_raw_parts(p, n)` is the wide pointer with thin part `p` and
/// count `n`, and its components are `p` and `n` themselves, with no unfold.
#[test]
fn a_constructed_slice_has_its_parts_as_components() {
    let _session = VerificationSession::enter();
    let built = from_raw_parts(
        thin(968_000),
        ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_word(count(
            968_001,
        ))),
    );
    let Ok(ProgramValue::Pointer(slice)) = evaluated(&built) else {
        panic!("a construction is a pointer value");
    };
    assert!(slice.is_wide());
    assert_eq!(slice.program_type(), bytes());
    assert_eq!(
        slice
            .element_count()
            .map(crate::kernel::test_terms::old_word)
            .as_ref(),
        Some(&count(968_001))
    );
    assert_eq!(ProgramValue::Pointer(slice.as_ptr()), thin(968_000));

    assert_eq!(
        evaluated(&SpecExpression::SliceLength(Box::new(built.clone()))),
        Ok(ProgramValue::UInt64(
            crate::kernel::RetainedUInt64::from_test_word(count(968_001))
        ))
    );
    assert_eq!(
        evaluated(&SpecExpression::SliceData(Box::new(built))),
        Ok(thin(968_000))
    );
}

#[test]
fn constructed_slice_length_keeps_the_written_conditional_count() {
    use crate::kernel::{MachineCastSpelling as S, MachineIntegerType as M, MachineOperandView};
    let _session = VerificationSession::enter();
    let guard = KernelTerm::variable(KernelType::Bool, Variable(968_050));
    let input = KernelTerm::variable(KernelType::Program(ProgramType::UInt32), Variable(968_051));
    let yes = KernelTerm::machine_cast_shared(S::UInt64From32, M::UInt32, M::UInt64, input.clone());
    let no = KernelTerm::machine_cast_shared(S::Generic, M::UInt32, M::UInt64, input.clone());
    let count = KernelTerm::machine_if_shared(M::UInt64, [guard.clone(), yes.clone(), no.clone()]);
    let data = thin(968_052);
    let built = SpecExpression::SliceFromRawParts {
        data: value(data.clone()),
        count: Box::new(SpecExpression::value(SpecValue::Shared(count.clone()))),
    };

    let exports = KernelTermExport::machine_export_count();
    let slice = evaluated_value(&built).unwrap();
    let pointer = slice.shared_pointer().expect("slice pointer");
    assert_eq!(slice.program_type(), bytes());
    let ProgramValue::Pointer(data) = data else {
        panic!("thin pointer");
    };
    assert_eq!(pointer.as_ptr().export().unwrap(), data);
    assert!(matches!(
        pointer.element_count_root().map(crate::kernel::MachineOperandView::Shared), Some(MachineOperandView::Shared(root)) if root == &count
    ));

    let project = || Box::new(SpecExpression::value(slice.clone()));
    let thin = evaluated_value(&SpecExpression::SliceData(project())).unwrap();
    assert!(
        thin.shared_pointer()
            .unwrap()
            .same_source_payload(data.shared())
    );
    let invalid = SpecExpression::SliceFromRawParts {
        data: project(),
        count: value(crate::kernel::test_terms::int32_literal_value(0)),
    };
    assert_eq!(
        evaluated_value(&invalid),
        Err(RuntimeError::ThinPointerRequired {
            operation: "`slice::from_raw_parts`",
        })
    );
    assert!(!slice.shared().unwrap().has_cached_native_argument());
    assert!(!count.has_cached_machine_leaf());

    let length = evaluated_value(&SpecExpression::SliceLength(Box::new(built))).unwrap();
    let root = length.shared().expect("shared length");
    assert_eq!(root, &count);
    let KernelTermNode::If { arguments } = root.node() else {
        panic!("a machine conditional");
    };
    assert_eq!(arguments, &[guard, yes, no]);
    for (arm, spelling) in arguments[1..].iter().zip([S::UInt64From32, S::Generic]) {
        assert!(matches!(
            MachineOperandView::Shared(arm).cast(),
            Some((actual, M::UInt32, M::UInt64, MachineOperandView::Shared(source)))
                if actual == spelling && source == &input
        ));
    }
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    assert!(!root.has_cached_machine_leaf());
}

/// The components of a named slice are its named thin part and the count
/// its name gives (2b-iii-a); rebuilding the slice from them gives the same
/// value, so every slice equals `from_raw_parts(s.as_ptr(), s.len())`.
#[test]
fn a_named_slice_rebuilds_from_its_components() {
    let _session = VerificationSession::enter();
    let named = named_slice(968_010);
    let ProgramValue::Pointer(slice) = &named else {
        panic!("a slice is a pointer value");
    };
    let length = evaluated(&SpecExpression::SliceLength(value(named.clone()))).unwrap();
    assert_eq!(
        length,
        ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_word(
            slice
                .element_count()
                .map(crate::kernel::test_terms::old_word)
                .expect("a wide pointer")
                .clone()
        ))
    );
    let ProgramValue::UInt64(variable) = &length else {
        panic!("a named slice's count is a variable: {length:?}");
    };
    assert_eq!(
        crate::kernel::MachineOperandView::Shared(variable.operand_root())
            .variable()
            .and_then(Variable::counted_slice),
        Some(Variable(968_010))
    );
    let data = evaluated(&SpecExpression::SliceData(value(named.clone()))).unwrap();
    assert_eq!(
        evaluated(&SpecExpression::SliceFromRawParts {
            data: value(data),
            count: value(length),
        }),
        Ok(named)
    );
}

/// A component of a thin pointer, a construction from a wide pointer, from a
/// pointer no slice has, or with a count that is not a `u64` is refused.
#[test]
fn slice_operations_refuse_operands_of_the_wrong_kind() {
    let _session = VerificationSession::enter();
    let count_root = KernelTerm::fixture_call(
        KernelType::Program(ProgramType::UInt64),
        "slice_count".into(),
        vec![],
    );
    let thin_pointer = Pointer::new(
        Address::symbolic(Variable(968025)),
        ProgramType::UInt8Pointer,
    );
    let wide = KernelTerm::shared_pointer_value(
        thin_pointer.shared().with_element_count(count_root.clone()),
    );
    let source = || {
        Box::new(SpecExpression::Value(
            SpecValue::Shared(wide.clone()).into(),
        ))
    };
    assert_eq!(
        evaluated(&SpecExpression::PointerOffset {
            pointer: source(),
            elements: value(crate::kernel::test_terms::int32_literal_value(0)),
            byte_width: 1,
        }),
        Err(RuntimeError::ThinPointerRequired {
            operation: "pointer arithmetic"
        })
    );
    let SpecValue::Shared(bounded) = evaluated_value(&SpecExpression::Subobject {
        pointer: source(),
        width: 3,
    })
    .unwrap() else {
        panic!("captured bounded slice")
    };
    let Some(crate::kernel::MachineOperandView::Shared(actual_count)) = bounded
        .pointer_payload()
        .unwrap()
        .element_count_root()
        .map(crate::kernel::MachineOperandView::Shared)
    else {
        panic!("captured count")
    };
    assert_eq!(actual_count, &count_root);
    assert!(!count_root.has_cached_native_argument());
    assert!(!wide.has_cached_native_argument());

    assert_eq!(
        evaluated(&SpecExpression::SliceLength(value(thin(968_020)))),
        Err(RuntimeError::TypeMismatch)
    );
    assert_eq!(
        evaluated(&SpecExpression::SliceData(value(ProgramValue::UInt64(
            crate::kernel::RetainedUInt64::from_test_word(count(968_021))
        )))),
        Err(RuntimeError::TypeMismatch)
    );
    assert_eq!(
        evaluated(&from_raw_parts(
            named_slice(968_022),
            ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_word(count(
                968_023
            )))
        )),
        Err(RuntimeError::ThinPointerRequired {
            operation: "`slice::from_raw_parts`",
        })
    );
    assert_eq!(
        evaluated(&from_raw_parts(
            crate::kernel::symbolic_call_result(ProgramType::VoidPointer, Variable(968_024)),
            ProgramValue::UInt64(crate::kernel::RetainedUInt64::from_test_word(count(
                968_025
            )))
        )),
        Err(RuntimeError::TypeMismatch)
    );
    assert_eq!(
        evaluated(&from_raw_parts(
            thin(968_026),
            crate::kernel::int32(count(968_027))
        )),
        Err(RuntimeError::TypeMismatch)
    );
}

/// A slice application's components are its thin part and its count, the
/// application's own (2b-iii-b-ii), read from the value with no unfold.
#[test]
fn a_slice_application_has_its_components() {
    let _session = VerificationSession::enter();
    let call = SpecExpression::PureFunctionApplication {
        name: "bytes_of".into(),
        arguments: vec![SpecPureFunctionArgument::Value(SpecExpression::value(
            crate::kernel::int32(count(968_030)),
        ))],
        result_type: bytes(),
        pointer_result: None,
        result_object_class: None,
    };
    let application = SharedPureApplication::intern_fixture(
        "bytes_of".into(),
        vec![PureFunctionArgument::Value(crate::kernel::int32(count(
            968_030,
        )))],
    );
    let length = evaluated_value(&SpecExpression::SliceLength(Box::new(call.clone()))).unwrap();
    let Some(KernelTermNode::ApplicationCount(count)) = length.shared().map(KernelTerm::node)
    else {
        panic!("length of a pure slice application must retain its count");
    };
    assert_eq!(count.application, application);
    let Ok(ProgramValue::Pointer(data)) = evaluated(&SpecExpression::SliceData(Box::new(call)))
    else {
        panic!("a slice's data is a pointer value");
    };
    assert!(!data.is_wide());
    assert_eq!(data.program_type(), ProgramType::UInt8Pointer);
    assert_eq!(
        data.address().base,
        AddressBase::PureFunctionApplication(application)
    );
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/spec/slice_operation_tests.rs");
}
