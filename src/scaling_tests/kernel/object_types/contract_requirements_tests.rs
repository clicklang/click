use super::*;

#[test]
fn nested_typed_uses_share_pointer_origin_analysis() {
    let mut samples = Vec::new();
    for count in [16, 64, 256, 1024] {
        let mut expression = variable("p");
        for _ in 0..count {
            expression = SpecExpression::PureFunctionApplication {
                call: crate::kernel::SpecPureCall::fixture_with_local(
                    "pointer_identity".to_string(),
                    crate::kernel::KernelType::Program(ProgramType::Int32Pointer),
                    vec![SpecPureFunctionArgument::ObjectPointer {
                        argument: Box::new(SpecPureFunctionArgument::Value(expression)),
                        object_class: class(),
                    }],
                    crate::kernel::ProgramType::Int32Pointer,
                ),
                pointer_result: Some(Arc::new(PurePointerResult {
                    classes: Default::default(),
                    arguments: BTreeSet::from([0]),
                })),
                result_object_class: None,
            };
        }
        let interface = interface(SpecProposition::Defined(typed(expression)));
        let (required, work) = crate::instrumentation::measure_deterministic_work(|| {
            declared_requirements(&interface)
        });
        assert_eq!(required, ObjectTypeRequirements::unit(0, class()));
        assert!(work > 0);
        samples.push((count, work));
    }
    for pair in samples.windows(2) {
        assert!(
            pair[1].1 <= pair[0].1 * (pair[1].0 / pair[0].0) * 2,
            "{samples:?}"
        );
    }
}

#[test]
fn conditional_origins_form_a_shared_graph_instead_of_expanded_prefix_sets() {
    let mut samples = Vec::new();
    for count in [16, 64, 256, 1024] {
        let mut expression = variable("p0");
        for index in 1..count {
            expression = SpecExpression::If {
                condition: Box::new(SpecProposition::Comparison {
                    left: SpecExpression::value(crate::kernel::test_terms::int32_literal_value(0)),
                    operator: ComparisonOperator::Equal,
                    right: SpecExpression::value(crate::kernel::test_terms::int32_literal_value(0)),
                }),
                then_branch: Box::new(expression),
                else_branch: Box::new(variable(format!("p{index}"))),
            };
        }
        let mut interface = FunctionContractInterface::new(
            ProgramType::Void,
            (0..count)
                .map(|i| ProgramParameter::new(format!("p{i}"), ProgramType::Int32Pointer))
                .collect(),
        );
        interface.set_contract_ensures(vec![SpecProposition::Defined(typed(expression))]);
        let (required, work) = crate::instrumentation::measure_deterministic_work(|| {
            declared_requirements(&interface)
        });
        assert_eq!(required.len(), count);
        assert!(work > 0);
        samples.push((count, work));
    }
    for pair in samples.windows(2) {
        assert!(
            pair[1].1 <= pair[0].1 * (pair[1].0 / pair[0].0) * 2,
            "{samples:?}"
        );
    }
}

#[test]
fn return_guarantee_analysis_visits_only_the_selected_declaration() {
    let mut samples = Vec::new();
    for count in [16, 64, 256, 1024] {
        let mut interface = returning(return_check());
        interface
            .contract_ensures
            .extend((0..count).map(|_| SpecProposition::Defined(typed(variable("other")))));
        let (class_found, work) = crate::instrumentation::measure_deterministic_work(|| {
            declared_return_class(&interface)
        });
        assert_eq!(class_found, Some(class()));
        assert!(work >= count);
        samples.push((count, work));
    }
    for pair in samples.windows(2) {
        assert!(
            pair[1].1 <= pair[0].1 * (pair[1].0 / pair[0].0) * 2,
            "{samples:?}"
        );
    }
}
