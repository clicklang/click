use super::*;
// Both symbolic bases and native spans reach call-framing readers.
#[test]
fn wide_call_ranges_are_undecided() {
    let base = Address::symbolic(Variable(984_000));
    let wide = crate::kernel::test_terms::uint64_range(
        base.clone(),
        crate::kernel::test_terms::uint64_literal(3),
        crate::kernel::test_terms::uint64_literal(1 << 33),
        1,
    );
    let other = wide.with_base(base.offset_by_bytes(1));
    let facts = PureFactContext::new();
    assert_eq!(
        candidate_memory_ranges_relation_by_bounds(&wide, &other, &facts),
        CandidateMemoryRangeRelation::SeparationUnproved
    );
    assert!(!candidate_memory_ranges_proven_separate(
        &wide, &other, &facts
    ));
}
// Wide resource bodies are opened, folded and queried without constructing
// signed loadability facts in the instance and ordinary-composite paths.
#[test]
fn wide_resource_body_loadability_preserves_native_span() {
    let _session = crate::kernel::VerificationSession::enter();
    let base = Address::symbolic(Variable(984_010));
    let segment = MemorySegment::new(
        ProgramExpression::value(ProgramValue::pointer(base.clone())),
        crate::kernel::program_expression::uint64_literal(0),
        crate::kernel::program_expression::uint64_literal(1 << 33),
    )
    .with_element_width(1);
    let schema = ResourceFieldSchema::new(vec![(
        "length".into(),
        ResourceFieldType::Program(ProgramType::UInt64),
    )])
    .unwrap();
    let definition = CompositeResourceDefinition::new(
        "wide",
        vec![],
        None,
        false,
        vec![ResourceSpec::owned_memory(segment)],
        vec![],
    )
    .with_instance_schema(Some(schema.clone()));
    let instance = ResourceInstance::new(
        InstanceId::from_variable(Variable(984_011)),
        "wide".into(),
        vec![].into(),
        schema,
        vec![AlgebraicValue::Program(ProgramValue::UInt64(
            crate::kernel::RetainedUInt64::literal(1 << 33),
        ))]
        .into(),
    )
    .unwrap();
    let held = ResourceFact::own(Resource::Instance(instance.clone()));
    let state = ExecutionState::new()
        .with_resource_context(ResourceContext::new().unchecked_with_fact(held.clone()));
    let facts = PureFactContext::new();
    let definitions = [definition.clone()];
    let opened = rewrite_resource_instance_selecting_children_unspelled(
        &state,
        &instance,
        &definition,
        &definitions,
        &facts,
        InstanceBodyOperation::Unfold,
        None,
    )
    .unwrap();
    assert!(opened.state.resources().facts().iter().any(|fact| {
        fact.memory_range()
            .is_some_and(|range| range.has_wide_bounds())
    }));
    let composite = ResourceFact::own(Resource::Composite {
        name: "wide".into(),
        arguments: vec![].into(),
    });
    let loadable = evaluate_composite_resource_loadable_propositions(
        &composite,
        &definitions,
        &state.program_point(),
        WitnessNames::Held(&ResourceContext::new(), composite.resource()),
        &facts,
    )
    .unwrap();
    assert!(
        loadable
            .iter()
            .any(|fact| matches!(fact, Proposition::MemoryLoadable { wide: true, .. }))
    );
}
