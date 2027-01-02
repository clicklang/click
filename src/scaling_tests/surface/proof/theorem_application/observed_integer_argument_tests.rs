// Scaling tests of `src/surface/proof/theorem_application.rs` (module `observed_integer_argument_tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

#[test]
fn integer_theorem_argument_capture_scales_with_unused_bindings_and_applications() {
    let mut work_samples = Vec::new();
    for size in [4usize, 16, 64, 256] {
        let source = "theorem reflexive(z: Integer) { ensures z == z by close(); }";
        let parsed = crate::surface::parser::parse_file_items(source).unwrap();
        let theorem = &parsed.theorem_definitions()[0];
        let application = TheoremApplication {
            name: "reflexive".into(),
            arguments: vec![SyntaxTerm::Call {
                name: "to_integer".into(),
                arguments: vec![SyntaxTerm::Binding("x".into())].into(),
            }]
            .into(),
        };
        let mut state = ExecutionState::new().with_local("x", int32(7u32));
        let mut values = ProgramValueBindings::new();
        values.insert("x".into(), int32(7));
        for i in 0..size {
            let name = format!("unused_{i}");
            state = state.with_local(name.clone(), int32(i as u32));
            values.insert(name, int32(i as u32));
        }
        let array_refs = BTreeMap::new();
        let algebraic_values = PersistentBinderMap::default();
        let integer_values = PersistentBinderMap::default();
        let retained_states = RecordedStates::default();
        let context = TheoremApplicationContext {
            parameters: ParameterBinding::default(),
            values: &values,
            array_refs: &array_refs,
            algebraic_values: &algebraic_values,
            pre_state: &state,
            post_state: &state,
            result: None,
            recorded_states: &retained_states,
            integer_values: &integer_values,
        };
        let assumptions = PureFactContext::new();
        let predicates = PredicateEnvironment::new(&[]);
        let functions = ClickFunctionEnvironment::new(&[]);
        let spec_definitions = SpecDefinitions::new(&predicates, &functions);
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            theorem_application_bindings(
                theorem,
                &application,
                &context,
                &assumptions,
                spec_definitions,
            )
        });
        let (_, _, _, bound) = result.unwrap();
        assert_eq!(
            bound.get("z"),
            Some(&crate::kernel::SpecIntegerExpression::Term(
                crate::kernel::IntegerTerm::constant_i64(7).into()
            ))
        );
        work_samples.push(work);
        let (result, repeated_work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..size {
                theorem_application_bindings(
                    theorem,
                    &application,
                    &context,
                    &assumptions,
                    spec_definitions,
                )?;
            }
            Ok::<_, String>(())
        });
        result.unwrap();
        assert_eq!(repeated_work, size * work);
    }
    assert!(
        work_samples.windows(2).all(|pair| pair[0] == pair[1]),
        "{work_samples:?}"
    );
}

/// Each application must supply the premise about its own argument. The
/// theorem declaration is shared even after a failed speculative application,
/// while the proof of an earlier application is never shared.
#[test]
fn theorem_clauses_are_elaborated_once_but_evidence_is_checked_at_every_use() {
    use crate::kernel::{CompareRelation, MachineIntegerType, test_terms as t};
    use crate::surface::lowering::count_clause_elaborations;
    use crate::surface::tests::raw_root_comparison;

    let parsed = crate::surface::parser::parse_file_items(
        "theorem negative(z: int32) { requires z < 0; ensures z < 0 by close(); }",
    )
    .unwrap();
    let environment = TheoremEnvironment::new(parsed.theorem_definitions());
    let predicates = PredicateEnvironment::new(&[]);
    let functions = ClickFunctionEnvironment::new(&[]);
    let definitions = SpecDefinitions::new(&predicates, &functions);
    let application = TheoremApplication {
        name: "negative".into(),
        arguments: vec![SyntaxTerm::Binding("x".into())].into(),
    };
    let expected = |id| {
        Proposition::condition_is(
            raw_root_comparison(
                MachineIntegerType::Int32,
                CompareRelation::LessThan,
                &t::int32_variable(id),
                &t::int32_literal(0),
            ),
            true,
        )
    };
    for uses in [1, 8, 64] {
        let scope = TheoremScope::new(&environment, definitions);
        let apply = |id, available: &[Proposition]| {
            let mut values = ProgramValueBindings::new();
            values.insert("x".into(), t::int32_variable_value(id));
            let state = ExecutionState::new()
                .with_local("x", t::int32_variable_value(id))
                .with_local("z", t::int32_literal_value(42));
            let context = TheoremApplicationContext {
                parameters: ParameterBinding::default(),
                values: &values,
                array_refs: &BTreeMap::new(),
                algebraic_values: &Default::default(),
                pre_state: &state,
                post_state: &state,
                result: None,
                recorded_states: &RecordedStates::default(),
                integer_values: &Default::default(),
            };
            // Even a true ambient premise must be explicitly cited.
            let ambient = assumptions_from_propositions(&[expected(id)]);
            instantiate_theorem_application_with_assumptions(
                &scope,
                &application,
                "caller",
                None,
                0,
                available,
                &ambient,
                &context,
                definitions,
            )
        };
        let (miss, first) = count_clause_elaborations(|| apply(918_000, &[]));
        assert!(miss.is_err());
        assert_eq!(first, 1, "the failed application reached its conclusion");
        let ((), further) = count_clause_elaborations(|| {
            for i in 0..uses {
                let id = 918_000 + i;
                let premise = expected(id);
                assert_eq!(
                    apply(id, std::slice::from_ref(&premise)).unwrap(),
                    std::slice::from_ref(&premise)
                );
                assert!(apply(id + 1, &[premise]).is_err());
            }
        });
        assert_eq!(
            further, 1,
            "only the first reached conclusion needs elaboration"
        );
    }
}

#[test]
fn resource_arguments_are_captured_without_elaborating_containment_propositions() {
    use crate::surface::lowering::count_clause_elaborations;

    let parsed = crate::surface::parser::parse_file_items(
        "theorem self_contains(r: Resource) { ensures contains(r, r) by close(); }",
    )
    .unwrap();
    let theorem = &parsed.theorem_definitions()[0];
    let predicates = PredicateEnvironment::new(&[]);
    let functions = ClickFunctionEnvironment::new(&[]);
    let definitions = SpecDefinitions::new(&predicates, &functions);
    let state = ExecutionState::new();
    let context = TheoremApplicationContext {
        parameters: ParameterBinding::default(),
        values: &ProgramValueBindings::new(),
        array_refs: &BTreeMap::new(),
        algebraic_values: &Default::default(),
        pre_state: &state,
        post_state: &state,
        result: None,
        recorded_states: &RecordedStates::new(),
        integer_values: &Default::default(),
    };
    let application = TheoremApplication {
        name: "self_contains".into(),
        arguments: vec![SyntaxTerm::Resource(Box::new(ResourceSubject::Emp))].into(),
    };
    for uses in [1, 8, 64] {
        let ((), elaborations) = count_clause_elaborations(|| {
            for _ in 0..uses {
                let bindings = theorem_resource_argument_bindings(
                    theorem,
                    &application,
                    &context,
                    &PureFactContext::new(),
                    definitions,
                )
                .unwrap();
                assert_eq!(bindings.get("r"), Some(&crate::kernel::Resource::Emp));
            }
        });
        assert_eq!(elaborations, 0);
    }
}

#[test]
fn definition_clauses_bind_arguments_independently_at_each_reveal() {
    use crate::surface::lowering::count_clause_elaborations;
    use crate::surface::proof::pure_theorems::{
        lower_pure_theorem_proposition, pure_theorem_context,
    };
    let file = crate::surface::parse(
        "function first(a: int32, b: int32) -> int32 { a }
         theorem swapped(a: int32, b: int32) { ensures a == b; }",
    )
    .unwrap();
    let functions = ClickFunctionEnvironment::new(file.click_function_definitions());
    let predicates = PredicateEnvironment::new(&[]);
    let definitions = SpecDefinitions::new(&predicates, &functions);
    let theorems = TheoremEnvironment::new(&[]);
    let theorem = &file.theorem_definitions()[0];
    let context = pure_theorem_context(theorem, definitions).unwrap();
    let Ensure::Proposition(source) = theorem.ensures()[0].ensure() else {
        unreachable!()
    };
    let goal = lower_pure_theorem_proposition(
        theorem.name(),
        source,
        context.contract_environment(),
        &context.point,
        definitions,
    )
    .unwrap();
    for n in [1, 8, 64] {
        let root = Proof::for_pure_surface_goal(
            crate::surface::ClaimId::test(theorem.name()),
            &context.requires,
            goal.clone(),
            source.clone(),
            &context,
            definitions,
            &theorems,
        );
        let (facts, count) = count_clause_elaborations(|| {
            (0..n)
                .map(|i| {
                    let names = if i % 2 == 0 { ["a", "b"] } else { ["b", "a"] };
                    let arguments = names
                        .map(|name| SyntaxTerm::Binding(name.into()))
                        .to_vec()
                        .into();
                    let branch = root
                        .driver()
                        .apply_step(ProofStep::Reveal(SyntaxProposition::PredicateCall {
                            name: "first".into(),
                            arguments,
                        }))
                        .unwrap();
                    branch.checked_facts()[0].clone()
                })
                .collect::<Vec<_>>()
        });
        assert_eq!(count, 1, "{n} applications of one defining equation");
        for (i, fact) in facts.iter().enumerate() {
            assert_eq!(*fact == facts[0], i % 2 == 0);
            assert!(!root.facts().contains_top_level(fact));
        }
    }
}
