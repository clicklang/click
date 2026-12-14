//! Slice-valued pure applications (`design/rust-slice-values.md`, step
//! 2b-iii-b-ii): `f(x)` of slice type is the wide pointer whose thin part is
//! based on the application and whose count is the application's count, and
//! a pass that rewrites the application's arguments rewrites the count's.
use super::*;
use crate::kernel::VerificationSession;

fn bytes() -> ProgramType {
    ProgramType::SlicePointer(SliceElement::UInt8)
}

fn int32(id: u64) -> OldMachineTerm {
    OldMachineTerm::var(Variable(id))
}

fn application(id: u64) -> SharedPureApplication {
    SharedPureApplication::intern(
        "bytes_of".into(),
        vec![PureFunctionArgument::Value(crate::kernel::int32(int32(id)))],
    )
}

fn call(result_type: ProgramType, id: u64) -> SpecExpression {
    SpecExpression::PureFunctionApplication {
        name: "bytes_of".into(),
        arguments: vec![SpecPureFunctionArgument::Value(SpecExpression::value(
            crate::kernel::int32(int32(id)),
        ))],
        result_type,
        pointer_result: None,
        result_object_class: None,
    }
}

fn evaluated(expression: &SpecExpression, legacy: bool) -> (SpecValue, Pointer) {
    let mut execution = ExecutionBudget::new();
    let mut budget = SpecEvaluation::logical(&mut execution);
    budget.machine_preparation_disabled = legacy;
    budget.machine_result_production_disabled = legacy;
    let mut paths = evaluate_spec_expression_paths_with_algebraic_bindings_in(
        SpecScope::unbound(&ExecutionState::new(), None),
        expression,
        &PureFactContext::new(),
        &mut budget,
    )
    .unwrap();
    assert_eq!(paths.len(), 1);
    let value = paths.remove(0).value;
    let ProgramValue::Pointer(pointer) = value.clone().into_native() else {
        panic!("a slice application is a pointer value");
    };
    (value, pointer)
}

/// The application's value is a wide pointer: its thin part is based on the
/// application at the element's pointer type, and its count is the
/// application's count, never an integer application of `bytes_of`. The
/// shared and native producers agree, and a `str` keeps its type.
#[test]
fn a_slice_application_names_both_components() {
    let _session = VerificationSession::enter();
    let (shared, slice) = evaluated(&call(bytes(), 967_000), false);
    assert!(matches!(
        shared.shared().map(KernelTerm::node),
        Some(KernelTermNode::PointerCall { .. })
    ));
    let Some(MachineOperandView::Shared(root)) = slice
        .shared()
        .element_count_root()
        .map(crate::kernel::MachineOperandView::Shared)
    else {
        panic!("typed slice count");
    };
    let KernelTermNode::ApplicationCount(count) = root.node() else {
        panic!("application count")
    };
    let AddressBase::PureFunctionApplication(producer) = &slice.address().base else {
        panic!("slice application")
    };
    assert_eq!(count.application.payload_id(), producer.payload_id());
    assert!(slice.is_wide());
    assert_eq!(slice.program_type(), bytes());
    let thin = slice.as_ptr();
    assert_eq!(thin.program_type(), ProgramType::UInt8Pointer);
    assert_eq!(
        thin.address().base,
        AddressBase::PureFunctionApplication(application(967_000))
    );
    let exports = KernelTermExport::machine_export_count();
    assert_eq!(slice.len(), Some(root));
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    assert_eq!(evaluated(&call(bytes(), 967_000), true).1, slice);
    assert_ne!(
        evaluated(&call(bytes(), 967_001), false).1.len(),
        slice.len()
    );

    let text = ProgramType::SlicePointer(SliceElement::Str);
    let (_, string) = evaluated(&call(text, 967_000), false);
    assert_eq!(string.program_type(), text);
    assert_eq!(string.counted_application(), slice.counted_application());
}

#[test]
fn count_observations_keep_each_producers_argument_descriptor() {
    let _session = VerificationSession::enter();
    let format = MachineIntegerType::UInt64;
    let word = int32(967_005);
    let boxed = PureFunctionArgument::Value(crate::kernel::int32(word.clone()));
    let retained = PureFunctionArgument::SharedMachine(SharedMachineIntegerTerm::intern(
        MachineIntegerType::Int32,
        word,
    ));
    for args in [[boxed.clone(), retained.clone()], [retained, boxed]] {
        let [first, second] =
            args.map(|arg| SharedPureApplication::intern("bytes_of".into(), vec![arg]));
        assert_eq!(first, second);
        let slice = pure_slice_application_value(&first, SliceElement::UInt8, bytes());
        assert_eq!(
            slice.whole_slice_application().unwrap().payload_id(),
            first.payload_id()
        );
        let mixed = slice.as_ptr().with_application_count(&second);
        assert!(mixed.whole_slice_application().is_none());
        let exports = KernelTermExport::machine_export_count();
        let written = mixed.shared().export().unwrap();
        assert_eq!(slice, written, "pointer equality compares logical lengths");
        assert!(!slice.same_written_slice_components(&written));
        assert!(mixed.same_written_slice_components(&written));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        let roots = [&first, &second].map(KernelTerm::application_count);
        assert_ne!(roots[0], roots[1]);
        for root in &roots {
            let exact = SharedMachineIntegerTerm::from_shared(format, root.clone()).unwrap();
            assert!(
                matches!(exact.operand_view(), MachineOperandView::Shared(word) if word == root)
            );
            assert!(!root.has_cached_machine_leaf());
        }
        let values = roots
            .each_ref()
            .map(|root| SharedMachineIntegerTerm::observe_shared(format, root.clone()).unwrap());
        assert_eq!(values[0], values[1]);
        for (observed, root) in values.iter().zip(&roots) {
            assert_eq!(observed.shared_operand(), Some(root));
            let MachineOperandView::Shared(written) = observed.operand_view() else {
                panic!("typed count observation");
            };
            assert_eq!(written, root);
        }
        for (application, root) in [first, second].into_iter().zip(roots) {
            let native = OldMachineTerm::PureApplicationCount(application.clone());
            let observed = SharedMachineIntegerTerm::intern(format, native);
            assert_eq!(observed, values[0]);
            let OldMachineTerm::PureApplicationCount(written) = observed.structural_value() else {
                panic!("count observation")
            };
            assert_eq!(written.payload_id(), application.payload_id());
            let KernelTermNode::ApplicationCount(count) = root.node() else {
                panic!("typed count")
            };
            assert_eq!(count.application.payload_id(), application.payload_id());
        }
    }
}

#[test]
fn substituting_an_independent_slice_count_preserves_both_producers() {
    let _session = VerificationSession::enter();
    let x = Variable(967_030);
    let other = application(967_031);
    let data = pure_slice_application_value(&other, SliceElement::UInt8, bytes()).as_ptr();
    let counted = application(x.0);
    let slice = ProgramValue::Pointer(data.with_application_count(&counted));
    let exports = KernelTermExport::machine_export_count();
    for (from, target) in [(Variable(967_039), x), (x, Variable(967_032))] {
        let ProgramValue::Pointer(result) =
            crate::kernel::reasoning::substitute_bitvector_variable_in_program_value(
                &slice,
                from,
                &crate::kernel::test_terms::int32_var(target),
            )
        else {
            panic!("a slice")
        };
        let AddressBase::PureFunctionApplication(address) = &result.address().base else {
            panic!("slice data application")
        };
        assert_eq!(address.payload_id(), other.payload_id());
        let count = result.counted_application().unwrap();
        assert_eq!(count.arguments(), application(target.0).arguments());
        if from != x {
            assert_eq!(count.payload_id(), counted.payload_id());
        }
        assert!(result.whole_slice_application().is_none());
    }
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

/// Substituting `y` for `x` in `bytes_of(x).len()`, or closing over and
/// renaming `x` in `bytes_of(x).len() == 7`, rewrites the count's application
/// as it rewrites the thin part's.
#[test]
fn rewriting_a_count_rewrites_its_application() {
    let _session = VerificationSession::enter();
    let (source_id, target_id) = (967_010, 967_011);
    let (x, y) = (Variable(source_id), Variable(target_id));
    let slice = ProgramValue::Pointer(pure_slice_application_value(
        &application(source_id),
        SliceElement::UInt8,
        bytes(),
    ));
    let replacement = crate::kernel::proof::term_rewrite::machine_variable_root(y);
    let source_root = crate::kernel::proof::term_rewrite::machine_variable_root(x);
    let mut rewrite =
        crate::kernel::proof::term_rewrite::TermRewrite::for_bits(&source_root, &replacement);
    let checked = rewrite
        .term(&Term::ProgramValue(slice.clone().into()))
        .into_program_value_native()
        .unwrap();
    assert!(rewrite.refusal().is_none());
    let renamed = crate::kernel::reasoning::substitute_bitvector_variable_in_program_value(
        &slice,
        x,
        &replacement,
    );
    for value in [checked, renamed] {
        let ProgramValue::Pointer(value) = value else {
            panic!("rewritten slice")
        };
        let producer = value
            .whole_slice_application()
            .expect("data and count keep the rewritten producer");
        assert_eq!(producer.arguments(), application(target_id).arguments());
        assert!(matches!(
            value
                .shared()
                .element_count_root()
                .map(crate::kernel::MachineOperandView::Shared),
            Some(MachineOperandView::Shared(_))
        ));
    }
    let count = |id| crate::kernel::KernelTerm::application_count(&application(id));
    let result = crate::kernel::test_terms::substitute_word(&count(source_id), x, &replacement);
    assert_eq!(result.ty(), count(source_id).ty());
    let mapped = crate::kernel::MachineOperandView::Shared(&result)
        .counted_application()
        .expect("rewritten application count");
    let target = application(target_id);
    // A count holds its own argument descriptors. Compare the producer
    // and all of its arguments independently of this allocation.
    assert_eq!(mapped, &target);
    assert_eq!(mapped.arguments(), target.arguments());
    assert_ne!(mapped, &application(source_id));
    let fact = |id| {
        Proposition::condition_is(
            crate::kernel::test_terms::conditions::uint64_equal(
                count(id),
                crate::kernel::test_terms::uint64_literal(7),
            ),
            true,
        )
    };
    let closed = crate::kernel::quantifiers::close_forall(
        BinderName::default(),
        x,
        Sort::ProgramInt32,
        &fact(967_010),
    )
    .expect("an int32 quantifier closes");
    let Proposition::ForAll { var, body, .. } = &closed else {
        panic!("a universal: {closed:?}");
    };
    assert_ne!(
        **body,
        fact(967_010),
        "closing rewrites the count's argument"
    );
    let renamed =
        crate::kernel::quantifiers::rename_quantified_variable(body, **var, y, &Sort::ProgramInt32)
            .expect("renames");
    assert_eq!(renamed, fact(967_011));
}
