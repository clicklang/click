// Scaling tests for Rust expression lowering: selected work is independent
// of unrelated functions, and total work grows with the selected functions.
use super::*;

#[test]
fn nested_value_lowering_uses_the_selected_rust_instances() {
    let config: serde_json::Value = serde_json::from_slice(include_bytes!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../design/charon-trial/owned-vectors/click.project.json"
    )))
    .unwrap();
    let config = serde_json::from_value(config["units"]["owned_vectors"]["crate"].clone()).unwrap();
    let source = include_bytes!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../design/charon-trial/owned-vectors/vecs.rs"
    ));
    let sources = BTreeMap::from([("vecs.rs".into(), source.to_vec())]);
    let mut export = super::super::charon::decode_crate(
        include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../design/charon-trial/owned-vectors/.click/captures/owned_vectors/vecs.rs.ullbc"
        )),
        "vecs.rs",
        source,
        Some(&config),
        Some(&sources),
    )
    .unwrap();
    let nested = super::super::names::qualified_name(["owned_vectors", "nested"]);
    let selected = export
        .functions
        .iter()
        .find(|f| f.name == nested)
        .unwrap()
        .clone();
    let original = export.functions.len();
    let mut baseline = None;
    for count in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        export.functions.truncate(original);
        export.functions.extend((0..count).map(|i| {
            let mut f = selected.clone();
            f.name = format!("unrelated_{i}");
            f
        }));
        let imported = ImportedTypes::enter(&export).unwrap();
        let functions = export
            .functions
            .iter()
            .map(|f| (f.name.as_str(), f))
            .collect();
        let (lowered, work) = crate::instrumentation::measure_deterministic_work(|| {
            lower_function(
                &export,
                None,
                &selected,
                &BTreeMap::new(),
                &BTreeMap::new(),
                &BTreeMap::new(),
                &functions,
            )
        });
        lowered.unwrap();
        let carriers = imported.into_carriers();
        let element = selected.parameters[0]
            .value_type
            .resource_type_name()
            .unwrap();
        let vector = carriers[&super::super::names::vec_type_name(&element)];
        assert_eq!(
            vector.primitive_instance().unwrap().arguments(),
            &[carriers[&element].algebraic_type().value_type()]
        );
        assert!(work > 0);
        assert_eq!(work, *baseline.get_or_insert(work));
    }
}

#[test]
fn narrow_remainder_lowering_has_bounded_selected_and_linear_total_work() {
    let mut export = super::super::charon::decode(
        include_bytes!(concat!(
            concat!(env!("CARGO_MANIFEST_DIR"), "/.."),
            "/design/charon-trial/narrow-remainder/.click/captures/widths/widths.rs.ullbc"
        )),
        "widths.rs",
        include_bytes!(concat!(
            concat!(env!("CARGO_MANIFEST_DIR"), "/.."),
            "/design/charon-trial/narrow-remainder/widths.rs"
        )),
    )
    .unwrap();
    let selected = export
        .functions
        .iter()
        .find(|f| f.name == "parity_u8")
        .unwrap()
        .clone();
    let mut samples = Vec::new();
    for count in [8, 32, 128] {
        let _session = crate::kernel::VerificationSession::enter();
        export.functions = (0..count)
            .map(|index| {
                let mut f = selected.clone();
                f.name = format!("parity_{index}");
                f
            })
            .collect();
        let functions = export
            .functions
            .iter()
            .map(|f| (f.name.as_str(), f))
            .collect();
        let (lowered, selected_work) = crate::instrumentation::measure_deterministic_work(|| {
            lower_function(
                &export,
                None,
                &export.functions[0],
                &BTreeMap::new(),
                &BTreeMap::new(),
                &BTreeMap::new(),
                &functions,
            )
        });
        lowered.unwrap();
        let (all, total_work) =
            crate::instrumentation::measure_deterministic_work(|| lower(&export));
        assert_eq!(all.unwrap().0.len(), count);
        samples.push((count, selected_work, total_work));
    }
    let (base_count, selected, total) = samples[0];
    assert!(selected > 0 && total > 0, "{samples:?}");
    for (count, selected_work, total_work) in &samples {
        assert!(*selected_work <= selected + 64, "{samples:?}");
        assert!(
            *total_work <= total * count / base_count + 128,
            "{samples:?}"
        );
    }
}

#[test]
fn returned_call_lowering_ignores_unrelated_function_declarations() {
    let mut baseline = None;
    for count in [16, 64, 256, 1024] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut export =
            crate::languages::rust::test_support::return_call_fixture("__rust_return_value");
        let selected = export.functions[1].clone();
        let identity = export.functions[0].clone();
        export.functions.extend((0..count).map(|index| {
            let mut function = identity.clone();
            function.name = format!("unrelated_{index}");
            function
        }));
        let functions = export
            .functions
            .iter()
            .map(|f| (f.name.as_str(), f))
            .collect();
        let (lowered, work) = crate::instrumentation::measure_deterministic_work(|| {
            lower_function(
                &export,
                None,
                &selected,
                &BTreeMap::new(),
                &BTreeMap::new(),
                &BTreeMap::new(),
                &functions,
            )
        });
        let lowered = lowered.unwrap();
        assert!(
            matches!(lowered.prelowered_kernel_function().unwrap().body(), ProgramStatement::Seq(body)
            if matches!(body.iter().last().map(|statement| statement.as_ref()), Some(ProgramStatement::Return(ProgramExpression::Cast { expression, .. })) if matches!(expression.as_ref(), ProgramExpression::StepResult { step: 0, .. })))
        );
        assert!(work > 0);
        assert_eq!(
            work,
            *baseline.get_or_insert(work),
            "{count} unrelated functions"
        );
    }
}

#[test]
fn staged_rust_operands_scale_with_captures_and_unrelated_parameters() {
    fn captures(statement: &ProgramStatement) -> usize {
        match statement {
            ProgramStatement::Seq(body) => body.iter().map(|item| captures(item)).sum(),
            ProgramStatement::StepValue { .. } => 1,
            _ => 0,
        }
    }

    let mut samples = Vec::new();
    for count in [8, 32, 128] {
        let mut export = crate::languages::rust::test_support::return_call_fixture("value");
        let mut value = E::Local {
            name: "value".into(),
        };
        for _ in 0..count {
            value = E::Binary {
                operator: "add".into(),
                left_type: Type::I32,
                right_type: Type::I32,
                left: Box::new(value),
                right: Box::new(E::Integer { value: 1 }),
            };
        }
        export.functions[1].mir.as_mut().unwrap().blocks[0].terminator =
            crate::languages::rust::schema::MirTerminator::ReturnValue { value };
        for unrelated in [0, 8, 32, 128] {
            let caller = &mut export.functions[1];
            caller.parameters.truncate(1);
            let template = caller.parameters[0].clone();
            caller.parameters.extend((0..unrelated).map(|index| {
                let mut parameter = template.clone();
                parameter.name = format!("unrelated_{index}").into();
                parameter
            }));
            let (lowered, work) =
                crate::instrumentation::measure_deterministic_work(|| lower(&export));
            let (functions, _) = lowered.unwrap();
            let body = functions[1].prelowered_kernel_function().unwrap().body();
            assert_eq!(captures(body), count - 1);
            samples.push((count, unrelated, work));
        }
    }
    let (_, _, baseline) = samples[0];
    assert!(baseline > 0);
    for (count, unrelated, work) in &samples {
        assert!(
            *work <= baseline * count / 8 + 64 * unrelated + 64,
            "{samples:?}"
        );
    }
}

/// Open N overlapping loans, then read each in just one arm of a diamond.
/// Both arms must release that reference without visiting every other loan
/// live across the join.
#[test]
fn shared_element_loans_follow_selected_uses() {
    use crate::languages::rust::{
        names,
        schema::{MirBlock, MirStatement as S, MirTerminator as T, Place, Span},
        test_support::mir_function,
    };
    let shared = |ty| Type::Reference {
        mutable: false,
        pointee: Box::new(ty),
    };
    let place = |name: MirLocalId, value_type: Type| Place {
        name,
        value_type,
        span: Span { line: 1, column: 1 },
    };
    let inputs = vec![
        place(
            "v".into(),
            shared(Type::Vec {
                element: Box::new(Type::U32),
            }),
        ),
        place("i".into(), Type::Usize),
    ];
    let mut index = names::qualified_name(["Vec", "index"]);
    names::push_type_argument(&mut index, "u32");
    let mut callee = mir_function(&index, inputs.clone(), vec![], vec![]);
    callee.core_method = Some("Vec::index".into());
    callee.mir = None;
    callee.external = true;
    callee.return_type = shared(Type::U32);
    let expiry = crate::languages::rust::standard_library::on_expiry(&callee).unwrap();
    let mut export = crate::languages::rust::test_support::return_call_fixture("x");
    export.functions = vec![callee];
    for count in [16, 64, 256] {
        let reference = |i| MirLocalId::Compiler(i as u32);
        let mut locals = vec![place("out".into(), Type::U32)];
        let mut blocks = Vec::new();
        let mut reads = Vec::new();
        for i in 0..count {
            locals.push(place(reference(i), shared(Type::U32)));
            locals.push(place(reference(count + i), shared(Type::U32)));
            blocks.push(MirBlock {
                statements: vec![],
                terminator_site: None,
                terminator: T::Call {
                    function: MirCallee::Direct(index.clone()),
                    arguments: inputs
                        .iter()
                        .map(|p| E::Local {
                            name: p.name.clone(),
                        })
                        .collect(),
                    destination: Some(reference(i)),
                    target: i + 1,
                    result: None,
                    owned_arguments: vec![],
                },
            });
            let deref = |index| E::Deref {
                reference: Box::new(E::Local {
                    name: reference(index),
                }),
                value_type: Type::U32,
            };
            reads.push((
                S::Assign {
                    target: E::Local {
                        name: reference(count + i),
                    },
                    value: E::Borrow {
                        place: Box::new(deref(i)),
                        value_type: shared(Type::U32),
                    },
                },
                S::Assign {
                    target: E::Local { name: "out".into() },
                    value: deref(count + i),
                },
            ));
        }
        for (reborrow, read) in reads {
            let branch = blocks.len();
            blocks.push(MirBlock {
                statements: vec![reborrow],
                terminator_site: None,
                terminator: T::If {
                    condition: E::Boolean { value: true },
                    then_target: branch + 1,
                    else_target: branch + 2,
                },
            });
            blocks.push(MirBlock {
                statements: vec![read],
                terminator_site: None,
                terminator: T::Goto { target: branch + 2 },
            });
        }
        blocks.push(MirBlock {
            statements: vec![],
            terminator_site: None,
            terminator: T::Return,
        });
        let mut selected = mir_function("reads", inputs.clone(), locals, blocks);
        selected.mir.as_mut().unwrap().unnamed_locals = (0..2 * count).map(reference).collect();
        let measure = |unrelated: usize| {
            // Compare two cold lowerings, including the same type interning.
            let _session = crate::kernel::VerificationSession::enter();
            let _imported = ImportedTypes::enter(&export).unwrap();
            let mut functions = BTreeMap::from([(index.as_str(), &export.functions[0])]);
            let others = (0..unrelated)
                .map(|i| format!("other_{i}"))
                .collect::<Vec<_>>();
            for name in &others {
                functions.insert(name.as_str(), &export.functions[0]);
            }
            let (lowered, work) = crate::instrumentation::measure_deterministic_work(|| {
                lower_function(
                    &export,
                    None,
                    &selected,
                    &BTreeMap::new(),
                    &BTreeMap::new(),
                    &BTreeMap::new(),
                    &functions,
                )
            });
            let lowered = lowered.unwrap();
            let function = lowered.prelowered_kernel_function().unwrap();
            fn endings(s: &ProgramStatement, expiry: &str) -> usize {
                match s {
                    ProgramStatement::Call { function_name, .. } => {
                        usize::from(function_name == expiry)
                    }
                    ProgramStatement::Seq(body) => body.iter().map(|s| endings(s, expiry)).sum(),
                    ProgramStatement::If {
                        then_branch,
                        else_branch,
                        ..
                    } => {
                        assert_eq!(endings(then_branch, expiry), 1);
                        assert_eq!(endings(else_branch, expiry), 1);
                        2
                    }
                    _ => 0,
                }
            }
            assert_eq!(endings(function.body(), &expiry), 2 * count);
            work
        };
        let work = measure(0);
        assert!(
            work >= count && work <= count * 128,
            "{work} for {count} loans"
        );
        assert_eq!(measure(count), work);
    }
}
