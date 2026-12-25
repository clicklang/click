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
    let ty = Type::Reference {
        mutable: true,
        pointee: Box::new(Type::U32),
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
                value_type: Type::U32,
            };
            match i % 4 {
                0 => statements.push(assign("out", read)),
                1 => statements.push(S::Assign {
                    target: read,
                    value: local("x"),
                }),
                2 => statements.push(assign("alias", local(&name))),
                _ => {
                    statements.push(assign("out", read.clone()));
                    statements.push(assign("other", read));
                }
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
            3 * n / 4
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
