// Each reborrow follows its own reference, even beside unrelated chains.
use super::*;

#[test]
fn a_borrowed_field_uses_only_its_own_stable_reads() {
    let value = E::EnumField {
        base: Box::new(E::Deref {
            reference: Box::new(local("slot")),
            value_type: Type::Enum {
                name: "Choice".into(),
            },
        }),
        name: "Choice".into(),
        variant: "Payload".into(),
        index: 0,
    };
    let record = Type::Record {
        name: "Pair".into(),
    };
    let field = |base| E::Field {
        base: Box::new(base),
        record: "Pair".into(),
        field: "b".into(),
    };
    let parameters = BTreeMap::from([(
        "slot".into(),
        Type::Reference {
            mutable: true,
            pointee: Box::new(Type::Enum {
                name: "Choice".into(),
            }),
        },
    )]);
    for n in [16, 64, 256] {
        let mut statements = vec![];
        let mut locals = vec![];
        for i in 0..n {
            let name = format!("binding{i}");
            let payload = match i % 8 {
                4 | 5 => Type::Box {
                    pointee: Box::new(record.clone()),
                },
                6 | 7 => record.clone(),
                _ => Type::U32,
            };
            let ty = Type::Reference {
                mutable: true,
                pointee: Box::new(payload.clone()),
            };
            locals.push(Place {
                value_type: ty.clone(),
                ..place(&name)
            });
            statements.push(assign(
                &name,
                E::Borrow {
                    place: Box::new(value.clone()),
                    value_type: ty.clone(),
                },
            ));
            let read = E::Deref {
                reference: Box::new(local(&name)),
                value_type: payload,
            };
            let boxed_field = || {
                field(E::Deref {
                    reference: Box::new(read.clone()),
                    value_type: record.clone(),
                })
            };
            match i % 8 {
                0 => statements.push(assign("out", read)),
                1 => statements.push(S::Assign {
                    target: read,
                    value: local("x"),
                }),
                2 => statements.push(assign("alias", local(&name))),
                3 => {
                    statements.push(assign("out", read.clone()));
                    statements.push(assign("other", read));
                }
                4 => statements.push(assign("out", boxed_field())),
                5 => statements.push(S::Assign {
                    target: boxed_field(),
                    value: local("x"),
                }),
                6 => statements.push(S::Assign {
                    target: field(read),
                    value: local("x"),
                }),
                _ => statements.push(assign(
                    "alias",
                    E::Borrow {
                        place: Box::new(field(read)),
                        value_type: Type::Reference {
                            mutable: true,
                            pointee: Box::new(Type::U32),
                        },
                    },
                )),
            }
        }
        let mut blocks = [MirBlock {
            statements,
            terminator_site: None,
            terminator: T::Return,
        }];
        let mut changed = blocks.clone();
        changed[0]
            .statements
            .push(assign("slot", local("other_slot")));
        let mut changed_locals = locals.clone();
        super::super::fold_borrowed_field_reads(&mut changed_locals, &mut changed, &parameters);
        assert_eq!(changed_locals.len(), n);
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            super::super::fold_borrowed_field_reads(&mut locals, &mut blocks, &parameters);
        });
        // Neither the direct field write nor the escaping reference is a read.
        assert_eq!(locals.len(), n / 2);
        assert_eq!(
            blocks[0]
                .statements
                .iter()
                .filter(|s| matches!(
                    s,
                    S::Assign {
                        value: E::EnumField { .. },
                        ..
                    }
                ))
                .count(),
            3 * n / 8
        );
        // The two boxed field accesses use the projected pointer in place.
        let projected = |e: &E| {
            matches!(e, E::Field { base, .. }
            if matches!(base.as_ref(), E::Deref { reference, .. }
                if matches!(reference.as_ref(), E::EnumField { index: 0, .. })))
        };
        assert_eq!(
            blocks[0]
                .statements
                .iter()
                .filter(|s| matches!(s,
                    S::Assign { target, value } if projected(target) || projected(value)
                ))
                .count(),
            n / 4
        );
        assert!((n..=6 * n).contains(&work), "{work} for {n} fields");
    }
}

#[test]
fn resolving_a_receiver_visits_only_its_reborrow_chain() {
    let object = Type::Collection {
        constructor: "Vec".into(),
        element: Box::new(Type::U32),
    };
    let ty = Type::Reference {
        mutable: true,
        pointee: Box::new(object.clone()),
    };
    let source = MirLocalId::Compiler(0);
    let unchanged = BTreeSet::from([source.clone()]);
    for n in [16, 64, 256] {
        let names: Vec<_> = (0..=n).map(MirLocalId::Compiler).collect();
        let types = names.iter().map(|name| (name, &ty)).collect();
        let assignments = names
            .windows(2)
            .map(|pair| {
                let temp = E::Borrow {
                    place: Box::new(E::Deref {
                        reference: Box::new(E::Local {
                            name: pair[0].clone(),
                        }),
                        value_type: object.clone(),
                    }),
                    value_type: ty.clone(),
                };
                (pair[1].clone(), temp)
            })
            .collect();
        for length in [1, n] {
            let (value, work) = crate::instrumentation::measure_deterministic_work(|| {
                super::super::resolve(
                    &MirLocalId::Compiler(length),
                    &assignments,
                    &unchanged,
                    &BTreeSet::new(),
                    &types,
                    &mut BTreeMap::new(),
                    &mut BTreeSet::new(),
                )
            });
            assert!(matches!(value, Some(E::Local { name }) if name == source));
            assert_eq!(work, length as usize + 1);
        }
    }
}

#[test]
fn vector_receivers_require_an_isolated_conversion() {
    use crate::languages::rust::test_support::mir_function;
    let methods = [
        "Vec::deref",
        "Vec::get",
        "Vec::deref_mut",
        "Vec::split_at_mut",
        "Vec::split_at",
    ]
    .map(|name| {
        let mut method = mir_function(name, vec![], vec![], vec![]);
        method.core_method = Some(name.into());
        (name.to_string(), method)
    })
    .into_iter()
    .collect();
    let invoke = |function: &str, arguments, dest: &str, target| {
        block(
            vec![],
            T::Call {
                function: callee(function, false),
                arguments,
                destination: Some(dest.into()),
                target,
                result: None,
                owned_arguments: vec![],
            },
        )
    };
    for n in [8, 64, 512] {
        let mut locals = Vec::new();
        let mut blocks = Vec::new();
        let mut temps = BTreeSet::new();
        for i in 0..n {
            let name = format!("s{i}");
            temps.insert(name.as_str().into());
            locals.push(place(&name));
            let (conversion, method) = match i % 3 {
                0 => ("Vec::deref", "Vec::get"),
                1 => ("Vec::deref", "Vec::split_at"),
                _ => ("Vec::deref_mut", "Vec::split_at_mut"),
            };
            blocks.push(invoke(conversion, vec![local("v")], &name, 2 * i + 1));
            blocks.push(invoke(
                method,
                vec![local(&name), local("i")],
                "slot",
                2 * i + 2,
            ));
        }
        blocks.push(block(vec![], T::Return));
        let mut reused = blocks.clone();
        reused[2 * n].statements.push(assign("other", local("s0")));
        assert!(
            super::super::slice_receivers(&mut locals.clone(), &mut reused, &temps, &methods)
                .is_err()
        );
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            super::super::slice_receivers(&mut locals, &mut blocks, &temps, &methods).unwrap();
        });
        assert!(locals.is_empty());
        assert!(
            matches!(&blocks[1].terminator,T::Call {arguments,..} if matches!(arguments.first(), Some(E::Local { name }) if name == &MirLocalId::from("v")))
        );
        assert!(work >= n && work < 32 * n, "n={n}, work={work}");
    }
}

/// The receiver is evaluated before an inline observer argument. The
/// conversion and its one copy must be private to this access.
#[test]
fn vector_receiver_survives_a_chain_of_observers_at_its_original_site() {
    use crate::languages::rust::{names, test_support::mir_function};
    let mut len = names::qualified_name(["Vec", "len"]);
    names::push_type_argument(&mut len, "u32");
    let mut receiver = place("v");
    receiver.value_type = Type::Reference {
        mutable: false,
        pointee: Box::new(Type::Collection {
            constructor: "Vec".into(),
            element: Box::new(Type::U32),
        }),
    };
    let slice = Type::Reference {
        mutable: false,
        pointee: Box::new(Type::Slice {
            element: Box::new(Type::U32),
        }),
    };
    let methods = [
        ("Vec::deref", "Vec::deref"),
        ("Vec::len", len.as_str()),
        ("Vec::split_at", "split"),
        ("Vec::get", "get"),
    ]
    .map(|(method, name)| {
        let mut f = mir_function(name, vec![receiver.clone()], vec![], vec![]);
        f.core_method = Some(method.into());
        f.return_type = if method == "Vec::deref" {
            slice.clone()
        } else {
            Type::Usize
        };
        (name.to_owned(), f)
    })
    .into_iter()
    .collect();
    let call = |name: &str, args, dest: &str, target| T::Call {
        function: callee(name, false),
        arguments: args,
        destination: Some(dest.into()),
        target,
        result: None,
        owned_arguments: vec![],
    };
    for (n, native) in [8, 64, 512]
        .into_iter()
        .flat_map(|n| [(n, false), (n, true)])
    {
        let mut blocks = vec![block(
            vec![],
            call("Vec::deref", vec![local("v")], "deref", 1),
        )];
        for i in 1..=n {
            blocks.push(block(
                vec![],
                call(&len, vec![local("v")], &format!("n{i}"), i + 1),
            ));
        }
        let mut locals = vec![place("deref")];
        let (access, saved, input) = if native {
            (
                "get",
                "deref",
                E::Borrow {
                    place: Box::new(local("deref")),
                    value_type: slice.clone(),
                },
            )
        } else {
            blocks[1].statements.push(assign("copy", local("deref")));
            locals.push(place("copy"));
            ("split", "copy", local("copy"))
        };
        blocks.push(block(
            vec![],
            call(access, vec![input, local("n1")], "result", n + 2),
        ));
        blocks.push(block(vec![], T::Return));
        let temps = locals.iter().map(|p| p.name.clone()).collect();
        let mut reused = blocks.clone();
        reused[n + 2].statements.push(assign("other", local(saved)));
        assert!(
            super::super::slice_receivers(&mut locals.clone(), &mut reused, &temps, &methods)
                .is_err()
        );
        let (nested, work) = crate::instrumentation::measure_deterministic_work(|| {
            super::super::slice_receivers(&mut locals, &mut blocks, &temps, &methods).unwrap()
        });
        assert!(nested.is_empty());
        assert_eq!(locals.len(), 1);
        assert_eq!(locals[0].value_type, receiver.value_type);
        let site = usize::from(!native);
        assert!(matches!(&blocks[site].statements[0],
            S::Assign { target: E::Local { name: dest }, value: E::Local { name } }
            if name == "v" && dest == saved));
        assert!(matches!(blocks[0].terminator, T::Goto { target: 1 }));
        assert!(work >= n && work <= 8 * n + 12, "n={n}, work={work}");
    }
}

/// One mention index covers every explicit drop. A second use or an
/// ended source lifetime must prevent substitution at just that site.
#[test]
fn explicit_enum_drops_bind_only_their_adjacent_moves() {
    use crate::languages::rust::schema::ValueDrop;
    for n in [16, 64, 256] {
        let mut blocks = Vec::new();
        let mut locals = Vec::new();
        let mut temps = BTreeSet::new();
        for i in 0..n {
            let target = format!("operand{i}");
            let source = format!("source{i}");
            let mut statements = vec![assign(&target, local(&source))];
            if i % 4 == 1 {
                statements.push(S::EndStorage {
                    local: source.as_str().into(),
                });
            } else if i % 4 == 2 {
                statements.insert(0, assign(&target, local("extra")));
            }
            let temp = Place {
                value_type: Type::Enum {
                    name: "Choice".into(),
                },
                ..place(&target)
            };
            if i % 4 != 3 {
                temps.insert(temp.name.clone());
            }
            blocks.push(block(
                statements,
                T::DropValue {
                    local: temp.name.clone(),
                    action: ValueDrop::Enum {
                        name: "Choice".into(),
                        destructor: Some("drop_choice".into()),
                        variants: vec![("Empty".into(), Vec::new())],
                    },
                    target: i + 1,
                },
            ));
            locals.push(temp);
        }
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            super::super::bind_enum_operands(&mut locals, &mut blocks, &temps);
        });
        assert_eq!(locals.len(), 3 * n / 4);
        for (i, block) in blocks.iter().enumerate() {
            let expected = if i % 4 == 0 {
                format!("source{i}")
            } else {
                format!("operand{i}")
            };
            assert!(
                matches!(&block.terminator, T::DropValue { local, .. } if local == expected.as_str())
            );
        }
        assert!((n..=12 * n).contains(&work), "{work} for {n} drops");
    }
}

#[test]
fn independent_record_arguments_cost_one_pass_over_the_transfers_and_call() {
    use crate::languages::rust::schema::OwnedArgument;
    // Mix moves and copies between unrelated leading and trailing arguments.
    for unrelated in [false, true] {
        let samples = [16, 64, 256].map(|n| {
            let mut statements = Vec::new();
            let mut arguments = vec![local("receiver")];
            let mut owned_arguments = Vec::new();
            let mut locals = Vec::new();
            let mut temporaries = BTreeSet::new();
            let count = if unrelated { 1 } else { n };
            if unrelated {
                arguments.extend((0..n).map(|i| local(&format!("unrelated{i}"))));
            }
            for i in 0..count {
                let name = format!("temporary{i}");
                let target = MirLocalId::from(name.as_str());
                let source = MirLocalId::from(format!("input{i}").as_str());
                temporaries.insert(target.clone());
                let record = "Packet".to_owned();
                locals.push(Place {
                    value_type: Type::Record { name: record.clone() },
                    ..place(&name)
                });
                owned_arguments.push(OwnedArgument {
                    index: arguments.len(),
                    local: Some(target.clone()),
                    record: record.clone(),
                    moved: true,
                });
                arguments.push(local(&name));
                statements.push(S::BeginStorage { local: target.clone() });
                statements.push(if i % 2 == 0 {
                    S::Move { target, source, record }
                } else {
                    S::Copy { target, source, record }
                });
            }
            arguments.push(local("tail"));
            let mut blocks = [block(statements, T::Call {
                function: callee("consume", false),
                arguments,
                owned_arguments,
                destination: None,
                result: None,
                target: 1,
            }), block(vec![], T::Return)];
            let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
                super::super::bind_owned_call_arguments(&mut locals, &mut blocks, &temporaries);
            });
            assert!(locals.is_empty() && blocks[0].statements.is_empty());
            let T::Call { owned_arguments, arguments, .. } = &blocks[0].terminator else { panic!() };
            for (i, transfer) in owned_arguments.iter().enumerate() {
                let input = format!("input{i}");
                assert_eq!(transfer.local.as_ref().unwrap().source_name(), Some(input.as_str()));
                assert!(matches!(&arguments[transfer.index], E::Local { name } if Some(name) == transfer.local.as_ref()));
                assert_eq!(transfer.moved, i % 2 == 0);
            }
            work
        });
        assert!(
            samples[0] > 0 && samples.windows(2).all(|p| p[1] <= 5 * p[0]),
            "{samples:?}"
        );
    }
}
