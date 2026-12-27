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
    let object = Type::Vec {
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
            super::super::vector_receivers(&mut locals.clone(), &mut reused, &temps, &methods)
                .is_err()
        );
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            super::super::vector_receivers(&mut locals, &mut blocks, &temps, &methods).unwrap();
        });
        assert!(locals.is_empty());
        assert!(
            matches!(&blocks[1].terminator,T::Call {arguments,..} if matches!(arguments.first(), Some(E::Local { name }) if name == &MirLocalId::from("v")))
        );
        assert!(work >= n && work < 32 * n, "n={n}, work={work}");
    }
}
