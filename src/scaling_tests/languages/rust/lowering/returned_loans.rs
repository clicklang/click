use super::*;

#[test]
fn published_loans_look_up_only_their_own_result_fields() {
    use crate::languages::rust::{
        LoanCall, LoanComponent, LoanDeclarations, LoanOpening, LoanTarget,
    };
    for n in [8, 64, 512] {
        let mut export = return_call_fixture("x");
        let mut f = wrapper("borrow", "");
        f.mir = None;
        f.external = true;
        f.return_type = Type::Tuple {
            components: vec![f.return_type; 3 * n],
        };
        export.functions = vec![f];
        let mut fields = Vec::new();
        for i in (0..n).rev() {
            fields.push(LoanOpening {
                target: LoanTarget::Field(3 * i),
                call: LoanCall {
                    operation: "Vec::index".into(),
                    inputs: vec![LoanInput::Parameter(0), LoanInput::Usize(i as u64)],
                },
            });
            let child = |field| LoanComponent {
                field,
                child: Some(LoanCall {
                    operation: "SliceRef::index".into(),
                    inputs: vec![LoanInput::Usize(0)],
                }),
            };
            fields.push(LoanOpening {
                target: LoanTarget::Product(vec![child(3 * i + 2), child(3 * i + 1)]),
                call: LoanCall {
                    operation: "Vec::split_at".into(),
                    inputs: vec![LoanInput::Parameter(0), LoanInput::Usize(i as u64)],
                },
            });
        }
        let declarations: LoanDeclarations =
            BTreeMap::from([("borrow".to_owned(), Some(LoanResult::Fields(fields)))]).into();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            link_openings(&mut export, &declarations);
            assert_eq!(export.functions.len(), 4);
            let index = FunctionIndex::with_declarations(&export, &declarations).unwrap();
            let LoanResult::Fields(fields) = &index.returns["borrow"].result else {
                panic!("independent fields")
            };
            assert_eq!(fields.len(), 2 * n);
            assert!(index.returns["borrow"].escapes.is_none());
            assert_eq!(index.companions.len(), 4);
            for (i, pair) in fields.as_chunks::<2>().0.iter().enumerate() {
                assert_eq!(pair[0].loan.projection.first_field(), Some(3 * i));
                assert_eq!(pair[0].loan.arguments, [LoanInput::Usize(i as u64)]);
                let group = pair[1].loan.projection.product().unwrap();
                assert_eq!(group.components[0].field, 3 * i + 2);
                assert_eq!(group.components[1].field, 3 * i + 1);
            }
        });
        assert!((n..=100 * n).contains(&work), "n={n}, work={work}");
    }
}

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
        assert!(
            names
                .iter()
                .all(|(name, mutable)| *mutable && name.starts_with("borrow"))
        );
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
        use crate::languages::rust::schema::{Enum, Variant};
        let reference = Type::Reference {
            mutable: false,
            pointee: Box::new(Type::U32),
        };
        export.enums.push(Enum {
            name: names::option_type_name("&u32"),
            has_drop: false,
            generic: Some("Option".into()),
            arguments: vec![reference.clone()],
            variants: vec![
                Variant {
                    name: "None".into(),
                    fields: vec![],
                    field_names: vec![],
                },
                Variant {
                    name: "Some".into(),
                    fields: vec![reference],
                    field_names: vec![],
                },
            ],
        });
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
        assert!(matches!(
            &index.returns["pick"].escapes,
            Some(Escapes::Alternatives(_))
        ));
        assert!(
            matches!(&index.returns["relay"].escapes, Some(Escapes::Together(blocks)) if blocks.as_slice() == [0])
        );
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
            trace_result(&f, &methods, &Shapes::default())
                .unwrap()
                .pop()
                .unwrap()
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
        assert!(
            matches!(&result.escapes, Some(Escapes::Together(blocks)) if blocks.as_slice() == [0])
        );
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
        let LoanResult::Fields(fields) = &index.returns["both"].result else {
            panic!("independent fields")
        };
        let [left, right] = fields.as_slice() else {
            panic!("two fields")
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
            trace_result(&f, &functions, &Shapes::default())
                .unwrap()
                .pop()
                .unwrap()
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

#[test]
fn remapped_loan_paths_share_the_layout_across_forwarding_calls() {
    // A wide flat declaration does not count as repeated expansion.
    for n in [16, 64, 256, 1024] {
        let mut optional = remapped(n);
        // An optional result has data-only variants. A direct reference
        // instead needs a path in each alternative.
        let variants = &mut optional.enums.last_mut().unwrap().variants;
        let reference = variants[n].fields[1].clone();
        for variant in variants[..n].iter_mut().skip(1).step_by(2) {
            variant.fields.insert(0, reference.clone());
        }
        for (mut export, direct) in [(optional, false), (indexed_reply(n), true)] {
            for i in 0..n {
                let mut f = wrapper(&format!("relay{i}"), "reply");
                f.return_type = export.functions[0].return_type.clone();
                export.functions.push(f);
            }
            let (index, work) = crate::instrumentation::measure_deterministic_work(|| {
                FunctionIndex::new(&export).unwrap()
            });
            let plan = |name: &str| {
                let LoanProjection::Path(path) =
                    &index.returns[name].result.members()[0].loan.projection
                else {
                    panic!("expected one path")
                };
                path.variants.as_ref().expect("a guarded projection")
            };
            let nodes = &plan("reply").nodes;
            assert_eq!(nodes.len(), 1);
            use crate::kernel::ProjectionCase;
            if direct {
                assert!(matches!(
                    plan("reply").carrier,
                    crate::kernel::ProjectionOutput::Field
                ));
                assert_eq!(nodes[0].cases[n], ProjectionCase::Pass(1));
                assert!(
                    nodes[0].cases[..n]
                        .iter()
                        .all(|c| *c == ProjectionCase::Pass(0))
                );
            } else {
                assert_eq!(nodes[0].cases[n], ProjectionCase::Wrap(1));
                for (i, case) in nodes[0].cases[..n].iter().enumerate() {
                    assert_eq!(
                        *case,
                        if i % 2 == 0 {
                            ProjectionCase::Empty
                        } else {
                            ProjectionCase::Wrap(0)
                        }
                    );
                }
                assert_eq!(
                    plan("reply").carrier.constructor(true).unwrap().0.instance,
                    names::option_type_name("&u32")
                );
            }
            assert!(std::sync::Arc::ptr_eq(plan("reply"), plan("relay0")));
            assert!(work >= 2 * n && work <= 40 * n, "n={n}, work={work}");
        }
    }
}

/// Each switch reads a temporary selected by the previous switch. Checking
/// its provenance by walking back to the opening each time would be quadratic.
#[test]
fn nested_tag_tests_reuse_the_selected_prefix() {
    for n in [16, 64, 256] {
        let mut export = remapped(1);
        let (wrapper, source) = export.functions.split_at_mut(1);
        let mir = wrapper[0].mir.as_mut().unwrap();
        let source = &mut source[0];
        let mut tail = 1;
        let mut next = E::Local {
            name: "slot".into(),
        };
        let switch = mir.blocks[1].clone();
        let original = export
            .enums
            .iter()
            .find(|e| e.name == names::option_type_name("&u32"))
            .unwrap()
            .clone();
        for i in 0..n {
            let mut layer = original.clone();
            layer.name = format!("Layer{i}");
            layer.variants[1].fields[0] = source.return_type.clone();
            layer.arguments[0] = source.return_type.clone();
            source.return_type = Type::Enum {
                name: layer.name.clone(),
            };
            let base = E::Local {
                name: format!("outer{i}").into(),
            };
            mir.blocks[tail].statements.push(S::Assign {
                target: next,
                value: E::EnumField {
                    base: Box::new(base.clone()),
                    name: layer.name.clone(),
                    variant: "Some".into(),
                    index: 0,
                },
            });
            let mut test = switch.clone();
            let T::Switch {
                scrutinee, cases, ..
            } = &mut test.terminator
            else {
                unreachable!()
            };
            *scrutinee = base.clone();
            cases[0].target = tail;
            next = base;
            tail = mir.blocks.len();
            mir.blocks.push(test);
            export.enums.push(layer);
        }
        let T::Call {
            destination,
            target,
            ..
        } = &mut mir.blocks[0].terminator
        else {
            unreachable!()
        };
        *target = tail;
        *destination = local(&next).cloned();
        let shapes = Shapes::new(&export, &carriers(&export));
        let source = &export.functions[1];
        let functions = BTreeMap::from([(source.name.as_str(), source)]);
        let (paths, work) = crate::instrumentation::measure_deterministic_work(|| {
            trace_result(&export.functions[0], &functions, &shapes).unwrap()
        });
        assert_eq!(paths.len(), 1);
        assert_eq!(paths[0].0.block, 0);
        assert!(work >= n && work <= 24 * n + 80, "n={n}, work={work}");
    }
}

/// An n-field product with just one backing must not compare each
/// opening with all the others. Every field has its own result path.
#[test]
fn shared_fields_index_the_same_backing_once_per_opening() {
    for n in [16, 64, 256] {
        let export = repeated(n, false);
        let (index, work) = crate::instrumentation::measure_deterministic_work(|| {
            FunctionIndex::new(&export).unwrap()
        });
        let LoanResult::Fields(fields) = &index.returns["repeat"].result else {
            panic!("expected fields")
        };
        assert_eq!(fields.len(), n);
        for (i, origin) in fields.iter().enumerate() {
            assert_eq!(origin.loan.projection.first_field(), Some(i));
            assert_eq!(origin.loan.receiver, 0);
        }
        assert!(work >= n && work <= 36 * n, "n={n}, work={work}");
    }
}

/// Repeated occurrences of an inner type branch exponentially in the
/// expanded match. Refuse before allocating the expanded tree.
#[test]
fn branching_carriers_bound_expansion_before_following_children() {
    for n in [16, 64, 256] {
        let mut export = remapped(1);
        let mut layer = export.enums.last().unwrap().clone();
        let mut value = layer.variants[1].fields[1].clone();
        for i in 0..n {
            layer.name = format!("Layer{i}");
            for arm in &mut layer.variants {
                arm.fields = vec![value.clone()];
            }
            value = Type::Enum {
                name: layer.name.clone(),
            };
            export.enums.push(layer.clone());
        }
        let shapes = Shapes::new(&export, &carriers(&export));
        let ty = shapes.reference(&value).unwrap();
        let carrier = shapes
            .opening(
                &Type::Enum {
                    name: names::option_type_name("&u32"),
                },
                ty,
                &mut BTreeMap::new(),
            )
            .unwrap();
        let (error, work) = crate::instrumentation::measure_deterministic_work(|| {
            shapes.projection(&value, carrier).unwrap_err()
        });
        assert!(error.contains("expanded match limit"), "{error}");
        assert!(work <= 2 * n + 1024, "n={n}, work={work}");
    }
}
