// Scaling tests of src/surface/validation/constructor_inference.rs.
use super::*;

#[test]
fn unconditional_program_predicates_check_only_their_receiver_and_its_bindings() {
    use crate::instrumentation::measure_deterministic_work;
    use SyntaxTerm as T;
    let _session = crate::kernel::VerificationSession::enter();
    let word = ClickType::Program(InterfaceType::UInt32);
    let mut costs = Vec::new();
    for size in [16, 64, 256] {
        let mut types = ConstructorTypes::new([], [], [], []);
        let declarations = Arc::get_mut(&mut types.declarations).unwrap();
        let member = "Release::valid";
        declarations.predicates.insert(
            member.into(),
            Signature {
                forwards_members: false,
                type_parameters: vec!["T".into()],
                parameters: vec![ClickType::Parameter("T".into())],
                result: Some(ClickType::Program(InterfaceType::Bool)),
            },
        );
        let projections = Arc::make_mut(&mut Arc::make_mut(&mut declarations.bounds).projections);
        for index in 0..size {
            projections.insert(
                format!("op{index}"),
                bounds::preconditions::Projection {
                    member: member.into(),
                    receiver: "x".into(),
                    body: None,
                },
            );
        }
        types.enter_declaration(
            (0..size).map(|i| (format!("x{i}"), word.clone())),
            &NO_TYPE_BOUNDS,
        );
        let check = |arg| {
            let mut args = CallArguments::typed(Box::new([word.clone()]), vec![arg]);
            types.projection("op0", &mut args)
        };
        let sum = |name: &str| {
            T::Add(
                Box::new(T::Binding(name.into())),
                Box::new(T::IntegerLiteral("1".into())),
            )
        };
        let (result, work) = measure_deterministic_work(|| check(sum("x0")));
        assert!(result.unwrap().is_some());
        costs.push(work);
        assert!(check(sum("missing")).is_err());
        assert!(check(T::Add(Box::new(bool_literal(false)), Box::new(sum("x0")))).is_err());
        // The condition is constant, but both branches need the domain
        // supplied by the explicit argument of the member.
        assert!(
            check(T::If {
                condition: Box::new(bool_truth(bool_literal(true))),
                then_branch: Box::new(T::Binding("x0".into())),
                else_branch: Box::new(bool_literal(false)),
            })
            .is_err()
        );
    }
    assert!(
        costs[0] > 0 && costs.windows(2).all(|pair| pair[0] == pair[1]),
        "{costs:?}"
    );
}

#[test]
fn inferred_sums_and_aliases_validate_in_source_order() {
    let _session = crate::kernel::VerificationSession::enter();
    let mut costs = Vec::new();
    for size in [16, 64, 256] {
        let sum = format!("x{}", " + 1".repeat(size));
        let literals = format!("0{}", " + 1".repeat(size));
        let mut aliases = String::from("let v0 = x; ");
        for i in 1..size / 2 {
            aliases.push_str(&format!("let v{i} = v{}; ", i - 1));
        }
        let last = size / 2 - 1;
        let source = format!(
            "function first<T>(x: T, y: T) -> T {{ x }}
             theorem observe(x: uint32, n: Integer) {{
                 ensures type_of(first(n, {sum})) == type(Integer);
                 ensures type_of(first(1, {literals})) == tag(pack({literals}));
                 ensures type_of(first({aliases}v{last} + 1, x)) == type(uint32);
             }}"
        );
        // Include expansion and the static query's validation in the
        // regression. Measure after the library has been loaded.
        let file = parser::parse(&source).unwrap();
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            validate_click_definitions(&file)
        });
        result.unwrap();
        costs.push(work);
    }
    for pair in costs.windows(2) {
        assert!(
            pair[0] > 0 && pair[0] < pair[1] && pair[1] <= 5 * pair[0],
            "{costs:?}"
        );
    }
}

#[test]
fn machine_context_resolves_only_the_selected_calls_and_restores_shadowed_types() {
    use SyntaxTerm as T;
    let _session = crate::kernel::VerificationSession::enter();
    let word = ClickType::Program(InterfaceType::UInt32);
    let byte = ClickType::Program(InterfaceType::UInt8);
    let mut costs = Vec::new();
    for size in [16, 64, 256] {
        // A generic function needs no unrelated generic datatype.
        let mut types = ConstructorTypes::new([], [], [], []);
        let functions = &mut Arc::get_mut(&mut types.declarations).unwrap().functions;
        let signature = || Signature {
            forwards_members: false,
            type_parameters: vec!["T".into()],
            parameters: vec![ClickType::Parameter("T".into())],
            result: Some(ClickType::Parameter("T".into())),
        };
        functions.insert("id".into(), signature());
        for index in 0..size {
            functions.insert(format!("other{index}"), signature());
        }
        types.enter_declaration([("x".into(), byte.clone())], &NO_TYPE_BOUNDS);
        let cost = |width| {
            let mut sum = T::IntegerLiteral("4294967295".into());
            for _ in 0..width {
                let call = T::Call {
                    name: "id".into(),
                    arguments: vec![T::Binding("x".into())].into(),
                };
                sum = T::Add(Box::new(sum), Box::new(call));
            }
            let (result, cost) = crate::instrumentation::measure_deterministic_work(|| {
                let T::MachineContext(ty, value) =
                    machine_context::annotate(InterfaceType::UInt32, sum).unwrap()
                else {
                    unreachable!()
                };
                types.with_bindings(&["x"], vec![Some(word.clone())], || {
                    machine_context::check(ty, &value, |operand| {
                        let actual = match operand {
                            T::ProgramExpression(ProgramExpression::Value(value)) => {
                                Some(generics::click_type_from_stored_value(value.retained()))
                            }
                            _ => types.known_type(operand),
                        };
                        assert_eq!(actual.as_ref(), Some(&word));
                        Ok(actual)
                    })
                })
            });
            result.unwrap();
            assert_eq!(
                types.binding_type(&T::Binding("x".into())),
                Some(byte.clone())
            );
            cost
        };
        costs.push((cost(4), cost(size)));
    }
    for pair in costs.windows(2) {
        let [(small, cost), (next, larger)] = pair else {
            unreachable!()
        };
        assert_eq!(small, next);
        assert!(cost < larger && *larger <= 5 * cost, "{costs:?}");
    }
}

#[test]
fn deferred_arithmetic_uses_only_the_selected_arguments_and_lexical_types() {
    use crate::instrumentation::measure_deterministic_work;
    use SyntaxTerm as T;
    let _session = crate::kernel::VerificationSession::enter();
    let mut samples = Vec::new();
    for size in [16, 64, 256] {
        let mut types = ConstructorTypes::new([], [], [], []);
        let functions = &mut Arc::get_mut(&mut types.declarations).unwrap().functions;
        let parameter = ClickType::Parameter("T".into());
        let signature = |arity| Signature {
            forwards_members: false,
            type_parameters: vec!["T".into()],
            parameters: vec![parameter.clone(); arity],
            result: Some(parameter.clone()),
        };
        functions.insert("first".into(), signature(2));
        functions.insert("wide".into(), signature(size));
        for index in 0..size {
            functions.insert(format!("other{index}"), signature(2));
        }
        let fixed = [
            ("x".to_owned(), ClickType::Program(InterfaceType::UInt8)),
            ("y".to_owned(), ClickType::Program(InterfaceType::UInt32)),
            ("n".to_owned(), ClickType::Integer),
        ];
        types.enter_declaration(
            fixed
                .into_iter()
                .chain((0..size).map(|i| (format!("unused{i}"), ClickType::Integer))),
            &NO_TYPE_BOUNDS,
        );
        // A source parameter and a lexical binder can have the same name.
        // Qualified lookup must still select the byte in the source index.
        types.program.borrow_mut().parameters = std::iter::once((
            "y".into(),
            (ClickType::Program(InterfaceType::UInt8), false),
        ))
        .chain((0..size).map(|i| {
            (
                format!("source{i}"),
                (ClickType::Program(InterfaceType::Int32), false),
            )
        }))
        .collect::<BTreeMap<_, _>>()
        .into();

        types.program.borrow_mut().local_references = Some(Arc::new(
            (0..size).map(|i| format!("reference{i}")).collect(),
        ));

        // The caller may rebind a name and leave the entire declaration
        // before execution reaches this obligation. Saving and re-opening
        // its scope must share all the original indices, at every size.
        let previous = types.bind("local", Some(ClickType::Integer));
        let saved = types.snapshot();
        assert!(
            saved
                .variables
                .names
                .shares_root_with(&types.variables.borrow().names)
        );
        types.restore(previous);
        let opened = saved.open();
        assert!(
            saved
                .variables
                .names
                .shares_root_with(&opened.variables.borrow().names)
        );
        assert!(Arc::ptr_eq(&types.declarations, &opened.declarations));
        assert!(Arc::ptr_eq(
            &types.program.borrow().parameters,
            &opened.program.borrow().parameters,
        ));
        assert!(Arc::ptr_eq(
            types.program.borrow().local_references.as_ref().unwrap(),
            opened.program.borrow().local_references.as_ref().unwrap(),
        ));
        assert!(opened.reads_reference("reference0"));
        let shadow = opened.introduce(None, &"reference0".into(), None, ClickType::Integer);
        assert!(!opened.reads_reference("reference0"));
        opened.restore(shadow);
        assert!(opened.reads_reference("reference0"));
        let name = |n: &str| T::Binding(n.into());
        let x = SurfaceBinder::from("x");
        let scope = opened.introduce(None, &x, None, ClickType::Integer);
        for _ in 1..size {
            let _ = opened.introduce(None, &x, None, ClickType::Integer);
        }
        assert_eq!(
            opened.binding_type(&name("outer.x")),
            Some(ClickType::Integer)
        );
        assert_eq!(
            opened.binding_type(&name(&format!("{}x", "outer.".repeat(size)))),
            Some(ClickType::Program(InterfaceType::UInt8)),
        );
        let captured = opened.snapshot();
        assert!(
            captured
                .variables
                .outer
                .shares_root_with(&opened.variables.borrow().outer)
        );
        opened.restore(scope);
        assert_eq!(opened.binding_type(&name("outer.x")), None);
        assert_eq!(types.binding_type(&name("local")), None);
        assert_eq!(
            opened.binding_type(&name("local")),
            Some(ClickType::Integer)
        );
        let sum = |width| {
            (0..width).fold(name("x"), |a, _| {
                T::Add(Box::new(a), Box::new(T::IntegerLiteral("1".into())))
            })
        };
        let fold_work = |width| {
            let body = T::Add(Box::new(sum(width)), Box::new(name("n")));
            let (is_integer, work) = measure_deterministic_work(|| {
                opened.integer_fold_body(&body, &"acc".into(), &"k".into())
            });
            assert!(is_integer);
            assert!(!opened.integer_fold_body(&body, &"n".into(), &"k".into()));
            assert_eq!(opened.binding_type(&name("n")), Some(ClickType::Integer));
            work
        };
        let measure = |values: Vec<T>, error: Option<&str>| {
            let function = if values.len() == 2 { "first" } else { "wide" };
            let mut arguments = CallArguments::from(values);
            let (result, work) = measure_deterministic_work(|| {
                opened.resolve_call(CallKind::Function, function, &mut arguments)
            });
            if let Some(error) = error {
                let message = result.unwrap_err();
                assert!(message.message().contains(error), "{message:?}");
            } else {
                result.unwrap();
                assert!(matches!(
                    arguments[0],
                    T::MachineContext(InterfaceType::UInt8, _) | T::IntegerContext(_)
                ));
            }
            work
        };
        let literal = || T::IntegerLiteral("1".into());
        let literals = || T::Add(Box::new(literal()), Box::new(literal()));
        let mut many = vec![sum(1); size];
        many[size - 1] = name("x");
        let last = measure(many.clone(), None);
        many[size - 2] = name("y");
        let conflict = measure(many, Some("both uint32 and uint8"));
        let (_, nested) = measure_deterministic_work(|| {
            let mut call = name("x");
            for _ in 0..size {
                let mut arguments = CallArguments::from(vec![sum(1), call]);
                types
                    .resolve_call(CallKind::Function, "first", &mut arguments)
                    .unwrap();
                call = T::Call {
                    name: "first".into(),
                    arguments,
                };
            }
            assert_eq!(
                types.binding_type(&call),
                Some(ClickType::Program(InterfaceType::UInt8))
            );
        });
        samples.push((
            [
                fold_work(4),
                measure(vec![literal(), literal()], None),
                measure(vec![literals(), literal()], None),
                measure(vec![sum(4), name("x")], None),
                measure(vec![sum(4), name("local")], None),
                measure(vec![sum(4), T::ProgramBinding("y".into())], None),
                measure(vec![sum(1), sum(1)], Some("ambiguous arithmetic")),
            ],
            [
                fold_work(size),
                measure(vec![literal(); size], None),
                measure(vec![literals(); size], None),
                measure(vec![sum(size), name("x")], None),
                measure(vec![sum(size), name("n")], None),
                last,
                conflict,
                nested,
            ],
        ));
    }
    for pair in samples.windows(2) {
        let [(fixed, small), (other, large)] = pair else {
            unreachable!()
        };
        assert_eq!(fixed, other);
        for (&a, &b) in small.iter().zip(large) {
            assert!(a > 0 && a < b && b <= 5 * a, "{samples:?}");
        }
    }
}

#[test]
fn unsigned_calculations_retain_their_bound_in_a_saved_scope() {
    use SyntaxTerm as T;
    let _session = crate::kernel::VerificationSession::enter();
    let types = ConstructorTypes::new([], [], [], []);
    let ty = ClickType::Parameter("U".to_owned());
    let mut costs = Vec::new();
    for size in [4, 16, 64, 256] {
        let mut bounds =
            TypeBounds::from([("U".to_owned(), TypeBound::from(["uintn".to_owned()]))]);
        for i in 0..size {
            bounds.insert(
                format!("Unused{i}"),
                TypeBound::from(["Packable".to_owned()]),
            );
        }
        types.enter_declaration([("x".to_owned(), ty.clone())], &bounds);
        let saved = types.snapshot();
        types.enter_declaration([], &NO_TYPE_BOUNDS);
        assert!(!types.is_unsigned_parameter("U"));
        let opened = saved.open();
        assert!(Arc::ptr_eq(
            &saved.variables.type_bounds,
            &opened.variables.borrow().type_bounds,
        ));
        let cost = |length| {
            let mut sum = T::Binding("x".into());
            for _ in 0..length {
                sum = T::Add(Box::new(sum), Box::new(T::IntegerLiteral("1".into())));
            }
            let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
                opened.push_expected(&mut sum, &ty).unwrap();
                let T::MachineContext(word, value) = &sum else {
                    panic!("missing unsigned parameter");
                };
                assert_eq!(machine_context::lexical_type(*word), ty);
                machine_context::check(*word, value, |leaf| {
                    let result = opened.known_type(leaf);
                    assert_eq!(result.as_ref(), Some(&ty));
                    Ok(result)
                })
                .unwrap();
            });
            work
        };
        // Compare the same prepared scope at each size. The first
        // calculation in a session may also initialize the parameter.
        let initial = cost(1);
        let fixed = cost(1);
        assert!(initial <= fixed + 1, "initial={initial}, fixed={fixed}");
        costs.push((fixed, cost(size)));
    }
    for pair in costs.windows(2) {
        assert_eq!(pair[0].0, pair[1].0, "{costs:?}");
        assert!(
            pair[0].0 > 0 && pair[0].1 < pair[1].1 && pair[1].1 <= 5 * pair[0].1,
            "{costs:?}"
        );
    }
}

#[test]
fn unsigned_word_operators_use_each_prepared_child_once() {
    use SyntaxTerm as T;
    let _session = crate::kernel::VerificationSession::enter();
    let types = ConstructorTypes::new([], [], [], []);
    let ty = ClickType::Parameter("U".to_owned());
    let mut work = Vec::new();
    for size in [4, 16, 64, 256] {
        let mut bounds =
            TypeBounds::from([("U".to_owned(), TypeBound::from(["uintn".to_owned()]))]);
        for i in 0..size {
            bounds.insert(
                format!("Unused{i}"),
                TypeBound::from(["Packable".to_owned()]),
            );
        }
        types.enter_declaration([("x".to_owned(), ty.clone())], &bounds);
        let cost = |length| {
            let mut expression = T::Binding("x".into());
            let ((), units) = crate::instrumentation::measure_deterministic_work(|| {
                for i in 0..length {
                    let a = Box::new(std::mem::replace(&mut expression, T::ResourceWildcard));
                    let b = Box::new(T::IntegerLiteral("1".into()));
                    let term = match i % 4 {
                        0 => T::BitwiseXor(a, b),
                        1 => T::ShiftLeft(a, b),
                        2 => T::Remainder(a, b),
                        _ => T::BitwiseNot(a),
                    };
                    expression = types.unsigned_operation(term).unwrap();
                    let T::MachineContext(word, value) = &expression else {
                        panic!("missing word context");
                    };
                    assert_eq!(machine_context::lexical_type(*word), ty);
                    machine_context::check(*word, value, |leaf| {
                        if let T::MachineContext(_, inner) = leaf {
                            assert!(!matches!(inner.as_ref(), T::MachineContext(..)));
                        }
                        let result = types.known_type(leaf);
                        assert_eq!(result.as_ref(), Some(&ty));
                        Ok(result)
                    })
                    .unwrap();
                }
            });
            units
        };
        let _first = cost(4);
        work.push((cost(4), cost(size)));
    }
    for pair in work.windows(2) {
        assert_eq!(pair[0].0, pair[1].0, "{work:?}");
        assert!(
            pair[0].0 > 0 && pair[0].1 < pair[1].1 && pair[1].1 <= 5 * pair[0].1,
            "{work:?}"
        );
    }
}
