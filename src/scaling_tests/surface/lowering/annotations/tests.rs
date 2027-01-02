// Scaling tests of `src/surface/lowering/annotations/tests.rs`: deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;
use crate::kernel::test_terms::{int32_var, scale_int32_root};

/// In `old(data[i])` the current proof can supply the index. A name
/// already declared at the selected point still means that declaration.
#[test]
fn historical_reads_capture_only_the_selected_local_declarations() {
    use crate::kernel::{LocalBindingId, LocalFunctionId};
    use crate::languages::interface::{ImportedFunction, ImportedParameter};
    use crate::surface::typed_surface::LeafType;

    let owner = LocalFunctionId::new(None, "read".into());
    let local = |name: &str, ordinal| {
        let id = LocalBindingId::new(owner.clone(), false, ordinal, Some(name.into()));
        id.initialize_program_type(ProgramType::Int32);
        id
    };
    let function = ImportedFunction::external(
        InterfaceType::Void,
        "read".into(),
        vec![ImportedParameter::new(InterfaceType::UInt8, "n".into())],
    );
    let predicates = PredicateEnvironment::new(&[]);
    let functions = ClickFunctionEnvironment::new(&[]);
    let before = ProgramPointSelector::test_entry("before".into());
    let mut states = RecordedStates::new();
    let prior = LocalBindingId::new(owner.clone(), false, 0, Some("i".into()));
    prior.initialize_program_type(ProgramType::UInt32);
    states.insert(
        before.clone(),
        ExecutionState::new().with_local(prior, crate::kernel::uint32(3)),
    );
    let work = [0, 16, 256].map(|count| {
        let mut current = ExecutionState::new()
            .with_local(local("i", 1), int32(1))
            .with_local(local("n", 2), int32(2));
        for index in 0..count {
            current = current.with_local(local(&format!("other{index}"), index + 3), int32(0));
        }
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            let variable = |name: &str| Box::new(SyntaxTerm::ProgramExpression(ProgramExpression::Variable(name.into())));
            for (read, expected) in [
                (SyntaxTerm::Old(variable("i")), ProgramType::Int32),
                (SyntaxTerm::Old(variable("n")), ProgramType::UInt8),
                (SyntaxTerm::At { selector: before.clone(), expression: variable("i") }, ProgramType::UInt32),
            ] {
                let proposition = SyntaxProposition::Comparison {
                    left: read.clone(),
                    operator: ComparisonOperator::Equal,
                    right: read,
                };
                let clause = elaborate_proof_clause(
                    &proposition,
                    &function,
                    None,
                    &Default::default(),
                    &Default::default(),
                    &Default::default(),
                    false,
                    Some(&states),
                    Some(&current),
                    SpecDefinitions::new(&predicates, &functions),
                );
                assert!(matches!(
                    &clause.surface,
                    SurfaceProposition::Comparison { left: SurfaceTerm::Old { operand } | SurfaceTerm::At { operand, .. }, .. }
                        if matches!(operand.as_ref(), SurfaceTerm::Name { ty: LeafType::Program(ty), .. } if *ty == expected)
                ), "{:?}", clause.surface);
            }
        });
        work
    });
    assert!(work[0] > 0);
    assert_eq!(work, [work[0]; 3]);
}

#[test]
fn predicate_integer_bindings_read_only_the_named_parameter() {
    use crate::instrumentation::measure_deterministic_work;
    use typing_environment::TypeScope;
    for width in [8, 64, 512] {
        let parameters = (0..width)
            .map(|i| FunctionParameter {
                click_type: if i + 1 == width {
                    ClickType::Integer
                } else {
                    ClickType::Program(InterfaceType::Int32)
                },
                name: format!("p{i}"),
                constant: false,
                pointee_constant: false,
                reference: false,
            })
            .collect::<Vec<_>>();
        let (scope, setup) =
            measure_deterministic_work(|| predicate_scope::PredicateScope::new(&parameters));
        assert_eq!(setup, width);
        let (_, reads) = measure_deterministic_work(|| {
            assert!(scope.is_integer_binding(&format!("p{}", width - 1)));
            assert!(!scope.is_integer_binding(&"p0".to_owned()));
            assert!(!scope.is_integer_binding(&"absent".to_owned()));
        });
        assert_eq!(reads, 3);
    }
}

#[test]
fn integer_certificate_lowering_scales_with_nodes_not_unrelated_bindings() {
    use crate::kernel::{IntegerTerm, SpecIntegerExpression};
    let surface = SyntaxProposition::Comparison {
        left: SyntaxTerm::Add(
            Box::new(SyntaxTerm::Binding("x".into())),
            Box::new(SyntaxTerm::IntegerLiteral("1".into())),
        ),
        operator: ComparisonOperator::GreaterThan,
        right: SyntaxTerm::Binding("x".into()),
    };
    let mut costs = Vec::new();
    for unrelated in [0, 64, 256, 1024] {
        let mut bindings = PersistentBinderMap::default();
        bindings = bindings.with_inserted(
            "x",
            SpecIntegerExpression::Term(IntegerTerm::var(Variable(7)).into()),
        );
        for index in 0..unrelated {
            bindings = bindings.with_inserted(
                format!("unused{index}"),
                SpecIntegerExpression::Term(IntegerTerm::var(Variable(index + 100)).into()),
            );
        }
        let mut node_costs = Vec::new();
        for nodes in [8, 16, 32, 64] {
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                for _ in 0..nodes {
                    lower_integer_arithmetic_proposition(&surface, &bindings).unwrap();
                }
            });
            node_costs.push(work);
        }
        for pair in node_costs.windows(2) {
            assert_eq!(pair[1], 2 * pair[0]);
        }
        costs.push(node_costs[0]);
    }
    assert!(costs.iter().all(|cost| *cost == costs[0]), "{costs:?}");
}

#[test]
fn proposition_state_selection_matches_full_context_without_unrelated_bindings() {
    let predicates = PredicateEnvironment::new(&[]);
    let functions = ClickFunctionEnvironment::new(&[]);
    let entry = ExecutionState::new().with_local("used", int32(1));
    let atom = |expression| SyntaxProposition::Comparison {
        left: expression,
        operator: ComparisonOperator::Equal,
        right: SyntaxTerm::Binding("late".into()),
    };
    let proposition = SyntaxProposition::And(
        Box::new(atom(SyntaxTerm::At {
            selector: ProgramPointSelector::test_entry("before".into()),
            expression: Box::new(SyntaxTerm::Binding("used".into())),
        })),
        Box::new(atom(SyntaxTerm::Old(Box::new(SyntaxTerm::Binding(
            "used".into(),
        ))))),
    );
    // The current locals' declared types, as a proof's current state gives
    // them.
    let current_type_state = ExecutionState::new()
        .with_local("used", int32(9))
        .with_local("late", int32(3));
    let mut costs = Vec::new();
    for size in [16, 64, 256, 1024] {
        let mut state = ExecutionState::new().with_local("used", int32(2));
        for index in 0..size {
            state = state.with_local(format!("unused{index}"), int32(index));
        }
        let mut retained_states = RecordedStates::new();
        retained_states.insert(ProgramPointSelector::test_entry("before".into()), state);
        let (mut lowerer, context) = fixed_state_elaboration(
            BTreeMap::new(),
            BTreeMap::new(),
            &entry,
            ProgramValueBindings::from([("used".into(), int32(1))]),
            ProgramValueBindings::from([("used".into(), int32(9)), ("late".into(), int32(3))]),
            None,
            &retained_states,
            SpecDefinitions::new(&predicates, &functions),
            BTreeSet::new(),
        );
        lowerer.local_type_state = Some(&current_type_state);
        let reference = lowerer
            .click_proposition_to_spec_proposition(&proposition, &context)
            .unwrap();
        let mut names = BTreeSet::new();
        collect_click_proposition_referenced_names(&proposition, &mut names);
        lowerer.capture_referenced_names = Some(Arc::new(names));
        let ((selected, projected), work) =
            crate::instrumentation::measure_deterministic_work(|| {
                let selected = lowerer
                    .click_proposition_to_spec_proposition(&proposition, &context)
                    .unwrap();
                let projected = lowerer
                    .point_environment(&ProgramPointSelector::test_entry("before".into()), &context)
                    .unwrap()
                    .unwrap();
                (selected, projected)
            });
        assert_eq!(selected, reference);
        assert_eq!(projected.values.len(), 2);
        assert!(
            matches!(projected.values.get(&"used".to_string()), Some(SpecBinding::Expression(SpecExpression::Value(value))) if value == &crate::kernel::StoredProgramValue::from(int32(2))
            )
        );
        assert!(
            matches!(projected.values.get(&"late".to_string()), Some(SpecBinding::Expression(SpecExpression::Value(value))) if value == &crate::kernel::StoredProgramValue::from(int32(3))
            )
        );
        costs.push(work);
    }
    assert!(
        costs.iter().all(|cost| *cost == costs[0]),
        "state selection costs: {costs:?}"
    );
}

/// Putting a lowered loop in place follows the loop's path from the body's
/// root, whose length is the loop's nesting depth: a sequence on the path
/// replaces its one statement and shares the rest. The kernel body was a
/// pair tree, and the walk this replaces found the loop by numbering the
/// loops of every statement before it, so a function's loops cost work
/// quadratic in its length
/// (see "Sequential loop clauses" in
/// `docs/internals/verification-efficiency.md`). A C block
/// lowers to a balanced tree of pairs, so the path to the first, middle and
/// last of 16 to 1,024 loops visits at most the tree's depth, two more
/// statements per fourfold size, and the result is what the walk builds.
#[test]
fn putting_a_lowered_loop_in_place_reads_its_path_not_the_loops_before_it() {
    let mut visits = Vec::new();
    for loops in [16, 64, 256, 1024] {
        let body = (0..loops)
            .map(|k| format!("    i = 0;\n    while (i < 4) {{ p[i] = {k}; i = i + 1; }}\n"))
            .collect::<String>();
        let function = crate::languages::c::syntax::parse_function(&format!(
            "int32 caller(int32* p) {{\n    int32 i;\n{body}    return 0;\n}}"
        ))
        .expect("the loops parse")
        .to_kernel_function();
        let body = function.body();
        let paths = KernelLoopPaths::of(body);
        let replacement = ProgramStatement::Loop {
            test: crate::kernel::LoopTestRegion::expression(
                crate::kernel::program_expression::int32_literal(0),
                crate::kernel::LoopTestPosition::BeforeBody,
            ),
            update: None,
            invariant: Vec::new(),
            invariant_checks: Vec::new(),
            effect_checks: Vec::new(),
            resource_specs: Vec::new(),
            ranking_measures: Vec::new(),
            structural_measure: None,
            backedge_target: None,
            natural_exit_target: None,
            body: Box::new(ProgramStatement::Skip),
        };
        let mut size_visits = Vec::new();
        for target in [0, loops / 2, loops - 1] {
            let before = kernel_loop_replacement_steps();
            let (replaced, original) = paths
                .replaced(body, target, &replacement)
                .expect("a top-level loop is put in place");
            size_visits.push(kernel_loop_replacement_steps() - before);
            let expected = kernel_loop_by_index(body, target, &mut 0).expect("the numbered loop");
            assert!(std::ptr::eq(original, expected));
            assert_eq!(
                Some(&replaced),
                kernel_loop_replaced(body, target, &mut 0, &replacement).as_ref(),
                "loop({target}) of {loops}"
            );
            let (ProgramStatement::Seq(old), ProgramStatement::Seq(new)) = (body, &replaced) else {
                panic!("a block body");
            };
            assert_eq!(
                old.iter()
                    .zip(new.iter())
                    .filter(|(old, new)| !std::sync::Arc::ptr_eq(old, new))
                    .count(),
                1,
                "loop({target}) of {loops} shares every other statement"
            );
        }
        visits.push(size_visits);
    }
    for (index, size) in visits.iter().enumerate().skip(1) {
        for (position, visited) in size.iter().enumerate() {
            assert!(
                *visited <= visits[0][position] + 2 * index,
                "putting a loop in place visits more than the depth of a longer body: {visits:?}"
            );
        }
    }
}

#[test]
fn mathematical_lowering_keeps_repeated_squares_shared_without_evaluation() {
    use crate::kernel::{IntegerTerm, SpecIntegerExpression};
    let expression = SyntaxTerm::Multiply(
        Box::new(SyntaxTerm::Binding("selected".into())),
        Box::new(SyntaxTerm::Binding("selected".into())),
    );
    let state = ExecutionState::new();
    let retained_states = RecordedStates::new();
    let predicates = PredicateEnvironment::new(&[]);
    let functions = ClickFunctionEnvironment::new(&[]);
    let (mut lowerer, mut context) = fixed_state_elaboration(
        BTreeMap::new(),
        BTreeMap::new(),
        &state,
        ProgramValueBindings::new(),
        ProgramValueBindings::new(),
        None,
        &retained_states,
        SpecDefinitions::new(&predicates, &functions),
        BTreeSet::new(),
    );
    for ordinary in [false, true] {
        let mut costs = Vec::new();
        for size in [16, 64, 256, 1024] {
            let mut bindings = PersistentBinderMap::default();
            for index in 0..size {
                bindings = bindings.with_inserted(
                    format!("unused{index}"),
                    SpecIntegerExpression::Term(IntegerTerm::constant_i64(index).into()),
                );
            }
            let mut value = IntegerTerm::constant_i64(2);
            for _ in 0..size {
                bindings = bindings.with_inserted(
                    "selected",
                    SpecIntegerExpression::Term(value.clone().into()),
                );
                context.integer_values = bindings.clone();
                let (lowered, work) = crate::instrumentation::measure_deterministic_work(|| {
                    if ordinary {
                        lowerer
                            .lower_written_integer_term(&expression, &context)
                            .unwrap()
                    } else {
                        lower_contract_integer_to_spec(&expression, &bindings).unwrap()
                    }
                });
                let SpecIntegerExpression::Term(lowered) = lowered else {
                    panic!("lowering must retain an Integer term");
                };
                let crate::kernel::IntegerNode::Binary(
                    crate::kernel::KernelIntegerOperator::Multiply,
                    left,
                    right,
                ) = lowered.node()
                else {
                    panic!("lowering must retain the multiplication instead of evaluating it");
                };
                assert_eq!(left, right, "the two operands share one retained DAG");
                assert!(left.same_node(&value.clone().into()));
                value = IntegerTerm::Multiply(left.clone(), right.clone());
                // The first operation interns constants; all subsequent reads are
                // shallow DAG roots, independent of depth and unrelated bindings.
                assert!(work < 64, "size={size}, work={work}");
                costs.push(work);
            }
        }
        assert!(costs.iter().max().unwrap() <= &64);
    }
}

/// A bare `b.f` in a fixed-state proof clause, where the current state no
/// longer holds `b` but the path retired it, reads the value `b` last held:
/// one held lookup and one retired lookup, flat as the state holds and
/// retires more unrelated instances. A held instance keeps its projection.
#[test]
fn a_bare_read_of_a_retired_instance_ignores_other_held_and_retired_instances() {
    use crate::kernel::{
        Address, AddressBase, InstanceId, PureFactContext, Resource, ResourceContext, ResourceFact,
        ResourceFieldSchema, ResourceFieldType, ResourceInstance,
    };
    let predicates = PredicateEnvironment::new(&[]);
    let functions = ClickFunctionEnvironment::new(&[]);
    let schema = ResourceFieldSchema::new(vec![(
        "value".into(),
        ResourceFieldType::Program(ProgramType::Int32),
    )])
    .unwrap();
    let instance = |identity: u64, value: u32| {
        let pointer = Address::new(
            AddressBase::ExternalArgument,
            scale_int32_root(int32_var(Variable(identity + 50_000)), 4),
        );
        ResourceInstance::new(
            InstanceId::from_variable(Variable(identity)),
            "cell".into(),
            vec![ProgramValue::pointer(pointer).into()].into(),
            schema.clone(),
            vec![int32(value).into()].into(),
        )
        .unwrap()
    };
    let access = |identity: u64| ResourceFieldAccess {
        owner: "b".into(),
        resource_name: "cell".into(),
        identity: InstanceId::from_variable(Variable(identity)).into(),
        children: vec![],
        field: "value".into(),
        field_index: 0,
        click_type: Some(ClickType::Program(InterfaceType::Int32)),
        point_scope: crate::surface::PointScope::Lexical,
    };
    let assumptions = PureFactContext::new();
    let entry = ExecutionState::new();
    let retained_states = RecordedStates::new();
    let mut samples = Vec::new();
    for size in [16, 32, 64, 128] {
        let mut resources = ResourceContext::new();
        for identity in 10_000..10_000 + size {
            let retired = ResourceFact::own(Resource::Instance(instance(identity, 1)));
            resources = resources
                .unchecked_with_fact(retired.clone())
                .without_fact_incrementally(&retired, &assumptions)
                .unwrap();
            resources = resources.unchecked_with_fact(ResourceFact::own(Resource::Instance(
                instance(identity + size, 2),
            )));
        }
        let target = ResourceFact::own(Resource::Instance(instance(1, 7)));
        resources = resources
            .unchecked_with_fact(target.clone())
            .without_fact_incrementally(&target, &assumptions)
            .unwrap();
        let state = ExecutionState::new().with_resource_context(resources);
        let (mut lowerer, context) = fixed_state_elaboration(
            BTreeMap::new(),
            BTreeMap::new(),
            &entry,
            ProgramValueBindings::default(),
            ProgramValueBindings::default(),
            None,
            &retained_states,
            SpecDefinitions::new(&predicates, &functions),
            BTreeSet::new(),
        );
        lowerer.local_type_state = Some(&state);
        let held = access(10_000 + size);
        assert!(
            lowerer
                .retired_bare_resource_field(held.identity, &held, &context)
                .is_none(),
            "a held instance keeps its projection"
        );
        let retired = access(1);
        let (value, work) = crate::instrumentation::measure_deterministic_work(|| {
            lowerer.retired_bare_resource_field(retired.identity, &retired, &context)
        });
        assert!(
            matches!(value, Some(AlgebraicValue::Program(value)) if value == int32(7)),
            "the retired instance's last value"
        );
        samples.push(work);
    }
    for pair in samples.windows(2) {
        assert!(pair[1] <= pair[0] + 16, "{samples:?}");
    }
}

#[test]
fn lowering_prepared_calls_and_constructors_reuses_the_selected_declaration() {
    use crate::instrumentation::measure_deterministic_work;
    let state = ExecutionState::new();
    let retained = RecordedStates::new();
    let predicates = PredicateEnvironment::new(&[]);
    let mut samples = Vec::new();
    for width in [16, 64, 256] {
        let name = "f".repeat(width);
        let model = "M".repeat(width);
        let source =
            format!("spec enum {model} {{ Done, }} function {name}(x: Integer) -> Integer {{ x }}");
        let file = parser::parse_file_items(&source).unwrap();
        let functions = ClickFunctionEnvironment::with_algebraic_types(
            file.click_function_definitions(),
            file.algebraic_type_definitions(),
        );
        let (mut lowerer, context) = fixed_state_elaboration(
            BTreeMap::new(),
            BTreeMap::new(),
            &state,
            ProgramValueBindings::new(),
            ProgramValueBindings::new(),
            None,
            &retained,
            SpecDefinitions::new(&predicates, &functions),
            BTreeSet::new(),
        );
        let term = SyntaxTerm::Call {
            name,
            arguments: vec![SyntaxTerm::IntegerLiteral("1".into())].into(),
        };
        let SurfaceTerm::Apply {
            definition,
            arguments,
        } = lowerer
            .elaborator()
            .integer_surface_term(term, &TypingEnvironment::of(&context))
        else {
            panic!("expected a plain Integer application")
        };
        let mut bind = |calls| {
            let (_, work) = measure_deterministic_work(|| {
                for _ in 0..calls {
                    let call = lowerer
                        .lower_click_function_call(&definition, &arguments, &context)
                        .unwrap();
                    assert_eq!(call.arguments().len(), 1);
                }
            });
            work
        };
        let once = bind(1);
        assert!(once > 0);
        assert_eq!(bind(width), width * once);
        let done = SyntaxTerm::AlgebraicConstructor {
            algebraic_type: AlgebraicTypeApplication::concrete(&model),
            variant: "Done".into(),
            arguments: vec![],
        };
        let selected = lowerer
            .elaborator()
            .algebraic_surface_term(done, &TypingEnvironment::of(&context));
        let (lowered, constructor) = measure_deterministic_work(|| {
            lowerer
                .lower_surface_algebraic(&selected, &context)
                .unwrap()
        });
        assert_eq!(lowered.algebraic_type.name(), model);
        samples.push((once, constructor));
    }
    crate::instrumentation::assert_constant_work(&samples);
}

#[test]
fn arithmetic_inference_visits_operands_and_parameters_not_unrelated_declarations() {
    use crate::instrumentation::measure_deterministic_work;
    use crate::kernel::{AlgebraicValueType, TypeParameterName};
    let collection = TypeParameterName::of(&crate::program_types::primitive_instance_type(
        "Collection",
        &[AlgebraicValueType::Program(ProgramType::UInt32)],
    ));
    let state = ExecutionState::new();
    let retained = RecordedStates::new();
    let predicates = PredicateEnvironment::new(&[]);
    let word = ClickType::Program(InterfaceType::UInt32);
    let mut samples = Vec::new();
    for width in [16, 64, 256] {
        let mut source = String::from("function identity<T>(x: T) -> T { x }");
        for i in 0..width {
            source.push_str(&format!(" function unused{i}(x: uint32) -> uint32 {{ x }}"));
        }
        let file = parser::parse_file_items(&source).unwrap();
        let functions = ClickFunctionEnvironment::new(file.click_function_definitions());
        let (mut lowerer, context) = fixed_state_elaboration(
            BTreeMap::new(),
            BTreeMap::new(),
            &state,
            ProgramValueBindings::new(),
            ProgramValueBindings::new(),
            None,
            &retained,
            SpecDefinitions::new(&predicates, &functions),
            BTreeSet::new(),
        );
        lowerer.program_parameter_types = std::sync::Arc::new(
            (0..width)
                .map(|i| (format!("p{i}"), ProgramType::Int32.ptr()))
                .chain([("v".into(), ProgramType::Parameter(collection))])
                .collect(),
        );
        let elaborator = lowerer.elaborator();
        let mut typing = TypingEnvironment::of(&context);
        typing.declare("x", word.clone());
        typing.declare("last", ClickType::Program(InterfaceType::Int32));
        for i in 0..width {
            typing.declare(format!("unused{i}"), ClickType::Integer);
        }
        // The constructor argument of a quantified payload is typed by
        // its binder, even where the same name declares a collection.
        let payload = SyntaxTerm::Binding("v".into());
        assert_eq!(
            elaborator.enum_program_value_type(&payload, &typing),
            Some(collection)
        );
        typing.declare("v", word.clone());
        let (operand, payload_work) =
            measure_deterministic_work(|| elaborator.native_operand(&payload, &typing));
        assert!(operand.is_some());
        // A binder hides a pointer for arithmetic. Its program-qualified
        // offset still has the source type, with one lookup per name.
        typing.declare("p0", word.clone());
        let unqualified = SyntaxTerm::Binding("p0".into());
        let qualified = SyntaxTerm::ProgramBinding("p0".into());
        let stride = |term| {
            elaborator
                .contract_pointer_element_width(term, &typing)
                .unwrap()
        };
        assert_eq!(stride(&unqualified), None);
        assert_eq!(stride(&qualified), Some(4));
        let offset = SyntaxTerm::Add(
            Box::new(qualified),
            Box::new(SyntaxTerm::IntegerLiteral("1".into())),
        );
        let (observed, query_work) = measure_deterministic_work(|| {
            crate::surface::validation::validate_query(
                &offset,
                elaborator.definitions,
                |name| typing.binding_click_type(name),
                |name| elaborator.qualified_program_type(name, &typing),
            )
        });
        assert_eq!(
            observed.unwrap(),
            Some(ClickType::Program(InterfaceType::Int32.ptr())),
        );
        assert!(query_work > 0);
        // A native quotient needs its operands to infer a type. A sum
        // already has a domain by the time it reaches the elaborator.
        let infer_native = |size, explicit: bool| {
            let mut quotient = SyntaxTerm::Binding("x".into());
            for _ in 0..size {
                quotient = SyntaxTerm::Divide(
                    Box::new(quotient),
                    Box::new(SyntaxTerm::IntegerLiteral("1".into())),
                );
            }
            let call = SyntaxTerm::Call {
                name: "identity".into(),
                arguments: CallArguments::typed(
                    if explicit {
                        vec![word.clone()].into()
                    } else {
                        Box::default()
                    },
                    vec![quotient],
                ),
            };
            let (ty, work) =
                measure_deterministic_work(|| elaborator.infer_value_type(&call, &typing));
            assert_eq!(ty.unwrap().as_ref(), Some(&word));
            work
        };
        let identity = functions.get("identity").unwrap();
        let parameters = vec![identity.parameters()[0].clone(); width];
        let unify = |arguments: &CallArguments| {
            measure_deterministic_work(|| {
                let actual = parameters.iter().zip(arguments).map(|(parameter, term)| {
                    elaborator
                        .infer_call_argument_type(parameter.click_type(), term, &typing)
                        .unwrap()
                });
                generics::infer_type_substitution(
                    "function",
                    "test",
                    identity.type_parameters(),
                    parameters.iter().map(|p| p.click_type()),
                    arguments,
                    actual,
                )
            })
        };
        let mut arguments =
            CallArguments::from(vec![SyntaxTerm::IntegerLiteral("1".into()); width]);
        let (defaults, all_literals) = unify(&arguments);
        assert_eq!(defaults.unwrap()["T"], ClickType::Integer);
        arguments[width - 1] = SyntaxTerm::Binding("x".into());
        let (resolved, last_binder) = unify(&arguments);
        assert_eq!(resolved.unwrap()["T"], word);
        arguments[0] = SyntaxTerm::Binding("x".into());
        arguments[width - 1] = SyntaxTerm::Binding("last".into());
        let (conflict, last_conflict) = unify(&arguments);
        assert!(conflict.unwrap_err().contains("both uint32 and int32"));
        arguments.types = vec![word.clone()].into();
        let (conflict, written_conflict) = unify(&arguments);
        assert!(conflict.unwrap_err().contains("both uint32 and int32"));
        let binders = (0..width).map(|i| format!("T{i}")).collect::<Vec<_>>();
        let types = vec![word.clone(); width];
        let (instance, written_types) = measure_deterministic_work(|| {
            generics::explicit_substitution("function", "wide", &binders, &types).unwrap()
        });
        assert_eq!(instance.len(), width);
        samples.push((
            [
                infer_native(4, false),
                infer_native(4, true),
                query_work,
                payload_work,
            ],
            [
                infer_native(width, false),
                infer_native(width, true),
                written_conflict,
                written_types,
                all_literals,
                last_binder,
                last_conflict,
            ],
        ));
    }
    for pair in samples.windows(2) {
        let [(fixed, small), (other, large)] = pair else {
            unreachable!()
        };
        assert_eq!(fixed, other);
        for (&smaller, &larger) in small.iter().zip(large) {
            assert!(
                smaller > 0 && smaller < larger && larger <= 5 * smaller,
                "{samples:?}"
            );
        }
    }
}

#[test]
fn machine_context_infers_a_match_on_a_program_enum_by_variant_name() {
    use crate::instrumentation::measure_deterministic_work;
    use crate::kernel::TypeParameterName;
    let _session = crate::kernel::VerificationSession::enter();
    let state = ExecutionState::new();
    let retained = RecordedStates::new();
    let predicates = PredicateEnvironment::new(&[]);
    let mut costs = Vec::new();
    for width in [16, 64, 256] {
        let name = format!("Shape{width}");
        let variants = (0..width)
            .map(|i| format!("V{i}(uint32)"))
            .collect::<Vec<_>>()
            .join(", ");
        let file = parser::parse_file_items(&format!("spec enum {name} {{ {variants} }}")).unwrap();
        let functions = ClickFunctionEnvironment::with_algebraic_types(
            file.click_function_definitions(),
            file.algebraic_type_definitions(),
        );
        let application = AlgebraicTypeApplication::concrete(&name);
        let shape = algebraic_kernel_type(&functions, &application).unwrap();
        let (lowerer, context) = fixed_state_elaboration(
            BTreeMap::from([(
                "s".into(),
                ProgramType::Parameter(TypeParameterName::of(&shape)),
            )]),
            BTreeMap::new(),
            &state,
            ProgramValueBindings::new(),
            ProgramValueBindings::new(),
            None,
            &retained,
            SpecDefinitions::new(&predicates, &functions),
            BTreeSet::new(),
        );
        // Only the program declaration records s's enum type. The field
        // has to be resolved in each arm, here in reverse declaration order.
        let value = SyntaxTerm::AlgebraicMatch {
            scrutinee: Box::new(SyntaxTerm::ProgramBinding("s".into())),
            arms: (0..width)
                .rev()
                .map(|i| crate::surface::AlgebraicMatchArm {
                    type_name: name.clone(),
                    variant: format!("V{i}"),
                    bindings: vec!["field".into()],
                    body: SyntaxTerm::Binding("field".into()),
                })
                .collect(),
        };
        let (result, work) = measure_deterministic_work(|| {
            lowerer
                .elaborator()
                .contract_expression_click_type(&value, &TypingEnvironment::of(&context))
        });
        assert_eq!(result, Some(ClickType::Program(InterfaceType::UInt32)));
        costs.push(work);
    }
    for pair in costs.windows(2) {
        assert!(
            pair[0] > 0 && pair[0] < pair[1] && pair[1] <= 7 * pair[0],
            "{costs:?}"
        );
    }
}
