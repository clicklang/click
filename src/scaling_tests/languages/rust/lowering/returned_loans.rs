use super::*;

/// Resolve a chain from its outer end beside as many independent loans.
/// Every call edge is followed once, even with the definitions in this
/// order. A subsequent lookup costs the same at every depth.
#[test]
fn forwarding_uses_resolved_origins_at_each_call() {
    for n in [8, 64, 512] {
        let mut export = return_call_fixture("x");
        let operation = library();
        let expected = standard_library::on_expiry(&operation).unwrap();
        let mut target = operation.name.clone();
        export.functions.clear();
        for i in 0..n {
            let name = format!("loan{i}");
            export.functions.push(wrapper(&name, &target));
            export
                .functions
                .push(wrapper(&format!("other{i}"), &operation.name));
            target = name;
        }
        export.functions.reverse();
        export.functions.push(operation);
        let (index, work) = crate::instrumentation::measure_deterministic_work(|| {
            FunctionIndex::new(&export).unwrap()
        });
        assert_eq!(index.returns.len(), 2 * n + 1);
        let LoanResult::Whole(origin) = &index.returns[&target].result else {
            panic!("one forwarded element")
        };
        assert_eq!(origin.loan.expiry.name(), expected);
        assert!(work >= 2 * n && work <= 32 * n, "n={n}, work={work}");
        let mut index = index;
        let (_, lookup) = crate::instrumentation::measure_deterministic_work(|| {
            index.resolve(&export.functions[1]).unwrap();
        });
        assert_eq!(lookup, 1);
    }
}

#[test]
fn borrowed_payloads_flow_outward_without_confusing_boxes_and_references() {
    use crate::languages::rust::schema::{Enum, Variant};
    for count in [16, 64, 256] {
        let mut export = crate::languages::rust::test_support::return_call_fixture("x");
        let mut field = Type::Reference {
            mutable: true,
            pointee: Box::new(Type::U32),
        };
        for i in 0..count {
            for (name, payload) in [
                (format!("borrow{i}"), field.clone()),
                (
                    format!("owner{i}"),
                    Type::Box {
                        pointee: Box::new(Type::U32),
                    },
                ),
            ] {
                export.enums.push(Enum {
                    has_drop: false,
                    name,
                    generic: None,
                    arguments: vec![],
                    variants: vec![Variant {
                        name: "Full".into(),
                        fields: vec![payload],
                        field_names: vec![],
                    }],
                });
            }
            field = Type::Enum {
                name: format!("borrow{i}"),
            };
        }
        export.enums.reverse();
        let (names, work) =
            crate::instrumentation::measure_deterministic_work(|| carriers(&export));
        assert_eq!(names.len(), count);
        assert!(names.iter().all(|name| name.starts_with("borrow")));
        assert_eq!(work, 3 * count);
    }
}

#[test]
fn conditional_origins_follow_each_arm_once() {
    let mut get = library();
    get.core_method = Some("Vec::get".into());
    get.name = names::path_name(&["Vec", "get"]);
    names::push_type_argument(&mut get.name, "u32");
    get.return_type = Type::Enum {
        name: names::option_type_name("&u32"),
    };
    for n in [8usize, 64, 512] {
        let mut f = wrapper("pick", &get.name);
        f.return_type = get.return_type.clone();
        f.parameters.push(Place {
            name: "flag".into(),
            value_type: Type::Bool,
            span: Span { line: 1, column: 1 },
        });
        let mir = f.mir.as_mut().unwrap();
        let mut second = mir.blocks[0].clone();
        let T::Call { arguments, .. } = &mut second.terminator else {
            unreachable!()
        };
        arguments[1] = E::UsizeInteger { value: 0 };
        mir.blocks.push(second);
        let first = mir.blocks[0].clone();
        for i in 0..n {
            mir.blocks.push(MirBlock {
                statements: vec![],
                terminator_site: None,
                terminator: T::Goto { target: i + 4 },
            });
        }
        mir.blocks[0].terminator = T::If {
            condition: E::Local {
                name: "flag".into(),
            },
            then_target: 3,
            else_target: 2,
        };
        mir.blocks.push(first);
        // relay(flag, v, i) returns pick(v, i, flag). The choice now has
        // one opening block, and all three parameter positions change.
        let mut relay = wrapper("relay", "pick");
        relay.return_type = get.return_type.clone();
        relay.parameters = f.parameters.clone();
        relay.parameters.rotate_right(1);
        let T::Call { arguments, .. } = &mut relay.mir.as_mut().unwrap().blocks[0].terminator
        else {
            unreachable!()
        };
        arguments.push(E::Local {
            name: "flag".into(),
        });
        let mut export = return_call_fixture("x");
        export.functions = vec![relay, f, get.clone()];
        let (index, work) = crate::instrumentation::measure_deterministic_work(|| {
            FunctionIndex::new(&export).unwrap()
        });
        let LoanResult::Choice {
            guard,
            arms: [selected, other],
        } = &index.returns["pick"].result
        else {
            panic!("one conditional projection")
        };
        assert_eq!(*guard, 2);
        assert_eq!(selected.loan.arguments, [LoanInput::Parameter(1)]);
        assert_eq!(other.loan.arguments, [LoanInput::Usize(0)]);
        let LoanResult::Choice {
            guard: 0,
            arms: [yes, no],
        } = &index.returns["relay"].result
        else {
            panic!("forwarded choice must use the caller's guard")
        };
        assert_eq!((yes.loan.receiver, no.loan.receiver), (1, 1));
        assert_eq!(yes.loan.arguments, [LoanInput::Parameter(2)]);
        assert_eq!(no.loan.arguments, [LoanInput::Usize(0)]);
        assert_eq!((yes.block, no.block), (Some(0), Some(0)));
        assert!(work >= n && work <= 16 * n, "n={n}, work={work}");
    }
}

/// Follow each selected child once, including when the innermost
/// projection is hundreds of splits away from the vector parameter.
#[test]
fn returned_split_paths_visit_each_projection_once() {
    let half = Type::Borrowed {
        constructor: "SliceRef".into(),
        element: Box::new(Type::U32),
    };
    let components = vec![half.clone(), half.clone()];
    let split = |owner: &str| {
        let mut name = names::qualified_name([owner, "split_at"]);
        names::push_type_argument(&mut name, "u32");
        let mut method = Function {
            return_type: Type::Tuple {
                components: components.clone(),
            },
            core_method: Some(format!("{owner}::split_at")),
            ..wrapper(&name, "")
        };
        if owner == "SliceRef" {
            method.parameters[0].value_type = half.clone();
        }
        method
    };
    let root = split("Vec");
    let inner = split("SliceRef");
    let methods = BTreeMap::from([(root.name.as_str(), &root), (inner.name.as_str(), &inner)]);
    let mut forwarding_cost = None;
    for n in [8, 64, 512] {
        let mut f = wrapper("window", &root.name);
        f.return_type = half.clone();
        let mir = f.mir.as_mut().unwrap();
        let mut receiver = f.parameters[0].name.clone();
        mir.blocks.clear();
        for i in 0..n {
            let pair: MirLocalId = format!("pair{i}").into();
            let method = if i == 0 { &root } else { &inner };
            mir.blocks.push(MirBlock {
                statements: vec![],
                terminator_site: None,
                terminator: T::Call {
                    function: method.name.as_str().into(),
                    arguments: vec![
                        E::Local { name: receiver },
                        E::Local {
                            name: f.parameters[1].name.clone(),
                        },
                    ],
                    owned_arguments: vec![],
                    destination: Some(pair.clone()),
                    result: None,
                    target: 2 * i + 1,
                },
            });
            receiver = if i + 1 == n {
                mir.return_place.clone()
            } else {
                format!("slice{i}").into()
            };
            mir.blocks.push(MirBlock {
                statements: vec![S::Assign {
                    target: E::Local {
                        name: receiver.clone(),
                    },
                    value: E::TupleField {
                        base: Box::new(E::Local { name: pair }),
                        components: components.clone(),
                        index: i % 2,
                    },
                }],
                terminator_site: None,
                terminator: if i + 1 == n {
                    T::Return
                } else {
                    T::Goto { target: 2 * i + 2 }
                },
            });
        }
        let ((path, origin), work) = crate::instrumentation::measure_deterministic_work(|| {
            returned_call(&f, &methods).unwrap()
        });
        assert_eq!(origin, root.name);
        assert_eq!(path.nested.len(), n - 1);
        assert_eq!(path.nested[0], (2 * n - 2, Some(1)));
        assert_eq!(path.projection, Some(0));
        assert!(work >= n && work <= 12 * n, "n={n}, work={work}");

        // A second function forwards this deep result. None of the
        // definition's sibling closures or MIR blocks follow it.
        let mut caller = wrapper("caller", &f.name);
        caller.return_type = half.clone();
        let mut export = return_call_fixture("x");
        export.functions = vec![root.clone(), inner.clone(), f];
        let mut index = FunctionIndex::new(&export).unwrap();
        assert_eq!(index.returns["window"].retired.len(), n);
        let (_, forwarding) = crate::instrumentation::measure_deterministic_work(|| {
            index.resolve(&caller).unwrap();
        });
        assert!(forwarding > 0);
        assert_eq!(forwarding, *forwarding_cost.get_or_insert(forwarding));
        let result = &index.returns["caller"];
        assert!(result.retired.is_empty());
        let LoanResult::Whole(origin) = &result.result else {
            panic!("forwarded slice")
        };
        assert_eq!(origin.block, Some(0));
        assert_eq!(origin.loan.receiver, 0);
    }
}

/// Both fields call the same chain of split helpers with different
/// vector arguments. Resolve that chain once, even in reverse order.
#[test]
fn split_fields_share_definitions_but_keep_separate_inputs() {
    let half = Type::Borrowed {
        constructor: "SliceRef".into(),
        element: Box::new(Type::U32),
    };
    let components = vec![half.clone(), half.clone()];
    let pair = Type::Tuple {
        components: components.clone(),
    };
    let mut name = names::qualified_name(["Vec", "split_at"]);
    names::push_type_argument(&mut name, "u32");
    for n in [8, 64, 512] {
        let mut export = return_call_fixture("x");
        export.functions = vec![Function {
            return_type: pair.clone(),
            core_method: Some("Vec::split_at".into()),
            external: true,
            mir: None,
            ..wrapper(&name, "")
        }];
        let mut target = name.clone();
        for i in 0..n {
            let mut helper = wrapper(&format!("helper{i}"), &target);
            helper.return_type = pair.clone();
            target = helper.name.clone();
            export.functions.push(helper);
        }
        let mut both = wrapper("both", &target);
        both.return_type = pair.clone();
        let mut second = both.parameters[0].clone();
        second.name = "w".into();
        both.parameters.push(second);
        let mir = both.mir.as_mut().unwrap();
        mir.blocks.insert(1, mir.blocks[0].clone());
        let mut fields = vec![];
        for (i, v) in ["v", "w"].into_iter().enumerate() {
            let T::Call {
                arguments,
                destination,
                target,
                ..
            } = &mut mir.blocks[i].terminator
            else {
                unreachable!()
            };
            *target = i + 1;
            arguments[0] = E::Local { name: v.into() };
            let local: MirLocalId = format!("pair{i}").into();
            *destination = Some(local.clone());
            fields.push(E::TupleField {
                base: Box::new(E::Local { name: local }),
                components: components.clone(),
                index: i,
            });
        }
        mir.blocks[2].statements.push(S::Assign {
            target: E::Local {
                name: mir.return_place.clone(),
            },
            value: E::TupleConstruct {
                components: components.clone(),
                fields,
            },
        });
        export.functions.push(both);
        export.functions.reverse();
        let (index, work) = crate::instrumentation::measure_deterministic_work(|| {
            FunctionIndex::new(&export).unwrap()
        });
        let LoanResult::Fields([left, right]) = &index.returns["both"].result else {
            panic!("two independent fields")
        };
        assert_eq!(left.loan.receiver, 0);
        assert_eq!(right.loan.receiver, 2);
        assert_eq!(index.returns["both"].retired.len(), 2);
        assert!(work >= n && work <= 32 * n, "n={n}, work={work}");
    }
}

/// A repeated local in the selected argument has one definition chain.
/// Unrelated assignments are indexed once and never visited by a lookup.
#[test]
fn computed_inputs_resolve_shared_copies_once() {
    let local = |name: &str| E::Local { name: name.into() };
    let add = |left, right| E::Binary {
        operator: "add".into(),
        left_type: Type::Usize,
        right_type: Type::Usize,
        left: Box::new(left),
        right: Box::new(right),
    };
    for n in [16, 32, 64, 128, 256] {
        let f = wrapper("computed", "slot");
        let mut chain = vec![("sum".into(), add(local("i"), E::UsizeInteger { value: 1 }))];
        let mut previous = local("sum");
        for i in 0..n {
            let name = format!("copy{i}");
            chain.push((name.clone().into(), previous));
            chain.push((format!("other{i}").into(), local("i")));
            previous = local(&name);
        }
        let definitions = chain
            .iter()
            .map(|(key, value)| (key, Some(Definition::Copy(value))))
            .collect();
        let functions = BTreeMap::new();
        let mut inputs = Inputs::new(&f, &functions, definitions, BTreeMap::new());
        let arguments = [add(previous.clone(), previous)];
        let (values, work) = crate::instrumentation::measure_deterministic_work(|| {
            inputs.arguments(&arguments).unwrap()
        });
        let LoanInput::Computed(expr) = &values[0] else {
            panic!("lost calculation")
        };
        let (LoanInput::Computed(left), LoanInput::Computed(right)) = (&expr.left, &expr.right)
        else {
            panic!("lost shared sum")
        };
        assert!(std::sync::Arc::ptr_eq(left, right));
        assert_eq!(left.left, LoanInput::Parameter(1));
        assert_eq!(left.right, LoanInput::Usize(1));
        assert!(
            work >= n && work <= 2 * n + 20,
            "resolve n={n}, work={work}"
        );
        let (_, lookup) = crate::instrumentation::measure_deterministic_work(|| {
            inputs.arguments(&arguments).unwrap()
        });
        assert_eq!(lookup, 5, "lookup n={n}");
    }
}

/// Pick one retained result out of many calls of the same method. The
/// selected call's argument, not the method's name, determines the receiver.
#[test]
fn observed_origins_index_retained_results_once() {
    let index = library();
    let mut name = names::qualified_name(["Vec", "len"]);
    names::push_type_argument(&mut name, "u32");
    let len = charon::core_declaration(
        &name,
        Type::Usize,
        [("v", index.parameters[0].value_type.clone())],
        "Vec::len".into(),
        index.span.clone(),
    );
    let functions = BTreeMap::from([(index.name.as_str(), &index), (len.name.as_str(), &len)]);
    for n in [8usize, 64, 512] {
        let mut f = wrapper("observed", &index.name);
        f.parameters[1].name = "other".into();
        f.parameters[1].value_type = f.parameters[0].value_type.clone();
        let mir = f.mir.as_mut().unwrap();
        let mut open = mir.blocks.remove(0);
        let exit = mir.blocks.pop().unwrap();
        let selected = n / 2;
        for i in 0..n {
            mir.blocks.push(MirBlock {
                statements: vec![],
                terminator_site: None,
                terminator: T::Call {
                    function: name.clone().into(),
                    arguments: vec![E::Local {
                        name: if i == selected { "other" } else { "v" }.into(),
                    }],
                    owned_arguments: vec![],
                    destination: None,
                    result: Some(i as u32),
                    target: i + 1,
                },
            });
        }
        let T::Call {
            arguments, target, ..
        } = &mut open.terminator
        else {
            unreachable!()
        };
        *target = n + 1;
        arguments[1] = E::CallResult {
            call: selected as u32,
            function: name.clone().into(),
            keeps: false,
        };
        mir.blocks.extend([open, exit]);
        let ((call, _), work) = crate::instrumentation::measure_deterministic_work(|| {
            returned_call(&f, &functions).unwrap()
        });
        assert!(matches!(
            &call.inputs[..],
            [
                LoanInput::Parameter(0),
                LoanInput::Observed { receiver: 1, .. }
            ]
        ));
        assert!(!call.transparent);
        assert!(work >= n && work <= 8 * n + 16, "n={n}, work={work}");
    }
}
