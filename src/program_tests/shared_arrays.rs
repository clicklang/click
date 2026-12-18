use super::*;
use crate::languages::rust::schema::MirLocalId;
use crate::languages::rust::schema::Place;

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: replay retained slice iterator Options"]
fn slice_iterator_option_fields_expand_and_replay() {
    use crate::languages::rust::schema::{MirStatement as S, MirTerminator as T};
    use crate::surface::{
        ProgramVerificationSession, expand_program_prepared_claim_source_by_label,
        without_implicit_solve_for_claim,
    };
    fn resize(ty: &mut Type, length: u64) {
        match ty {
            Type::Reference { pointee, .. } => resize(pointee, length),
            Type::Array { length: size, .. } => *size = length,
            _ => {}
        }
    }

    for (enumerated, length) in [(false, 0), (false, 4), (true, 0), (true, 4)] {
        let mut export = decode(
                include_bytes!("../../design/charon-trial/array-iteration/.click/captures/iteration/iteration.rs.ullbc"),
                "iteration.rs",
                include_bytes!("../../design/charon-trial/array-iteration/iteration.rs"),
            ).unwrap();
        export.functions.retain(|f| f.name == "signed");
        let function = &mut export.functions[0];
        let mir = function.mir.as_mut().unwrap();
        for local in function.parameters.iter_mut().chain(&mut mir.locals) {
            resize(&mut local.value_type, length);
        }
        // Retain a next result through its tag dispatch. The ordinary
        // importer binds the payload directly in this fixture.
        let option = MirLocalId::from("next_option");
        let header = mir
            .blocks
            .iter()
            .position(|block| {
                matches!(
                    block.terminator,
                    T::If {
                        condition: E::SharedArrayHasNext { .. },
                        ..
                    }
                )
            })
            .unwrap();
        let T::If {
            condition: E::SharedArrayHasNext { iterator },
            then_target,
            else_target,
        } = mir.blocks[header].terminator.clone()
        else {
            unreachable!()
        };

        let place = mir
            .locals
            .iter()
            .find(|local| local.name == iterator)
            .unwrap();
        let Type::SharedArrayIterator { element } = &place.value_type else {
            unreachable!()
        };
        let element = element.clone();
        let span = place.span.clone();
        let option_type = if enumerated {
            let target = MirLocalId::from("enumerated_iterator");
            mir.locals.push(Place {
                name: target.clone(),
                value_type: Type::EnumerateIterator {
                    element: element.clone(),
                },
                span: span.clone(),
            });
            mir.blocks[header].statements.push(S::EnumerateInitialize {
                target: target.clone(),
                source: iterator,
            });
            mir.blocks[header].statements.push(S::EnumerateNext {
                iterator: target,
                option: Some(option.clone()),
                index: None,
                element: None,
                taken: None,
            });
            Type::EnumerateOption {
                element: element.clone(),
            }
        } else {
            mir.blocks[header].statements.push(S::SharedArrayNext {
                iterator,
                option: Some(option.clone()),
                payload: None,
                taken: None,
            });
            Type::SharedArrayOption {
                element: element.clone(),
            }
        };
        mir.blocks[header].terminator = T::If {
            condition: E::SharedArrayOptionTag {
                option: option.clone(),
            },
            then_target,
            else_target,
        };
        for target in [then_target, else_target] {
            let statements = &mut mir.blocks[target].statements;
            let position = statements
                .iter()
                .position(|s| matches!(s, S::SharedArrayNext { .. }))
                .unwrap();
            let S::SharedArrayNext { payload, taken, .. } = statements.remove(position) else {
                unreachable!()
            };
            assert_eq!(taken, Some(target == then_target));
            if let Some(name) = payload {
                let payload = E::SharedArrayOptionElement {
                    option: option.clone(),
                };
                // An enumeration's `Some` holds the tuple `(index, &x)`.
                let component = |index| E::TupleField {
                    base: Box::new(payload.clone()),
                    components: vec![
                        Type::Usize,
                        Type::Reference {
                            mutable: false,
                            pointee: element.clone(),
                        },
                    ],
                    index,
                };
                statements.insert(
                    position,
                    S::Assign {
                        target: E::Local { name },
                        value: if enumerated {
                            component(1)
                        } else {
                            payload.clone()
                        },
                    },
                );
                if enumerated {
                    statements.insert(
                        position + 1,
                        S::Assert {
                            condition: E::Binary {
                                operator: "eq".into(),
                                left_type: Type::Usize,
                                right_type: Type::Usize,
                                left: Box::new(component(0)),
                                right: Box::new(E::UsizeInteger { value: 0 }),
                            },
                            message: "first enumeration index".into(),
                        },
                    );
                }
            } else {
                assert_eq!(target, else_target);
            }
        }
        mir.locals.push(Place {
            name: option.clone(),
            value_type: option_type,
            span: span.clone(),
        });
        mir.locals
            .extend(["some", "pointer", "index"].map(|field| Place {
                name: format!("{option}_{field}").into(),
                value_type: Type::Usize,
                span: span.clone(),
            }));

        let expected = if length == 0 { "0" } else { "old(words[0])" };
        let source = format!(
            r#"verifying "iteration.rs";
                fn signed(words: &[i32; {length}]) -> i32 {{
                    views words[0..{length}];
                    ensures result == {expected};
                }} by {{ step_until(function.exit); close(); }}"#
        );
        let prepared = prepared_for_test(export).unwrap();
        let claim = "} ‸by {";
        let expanded = expand_program_prepared_claim_source_by_label(
            &source,
            &prepared,
            &crate::surface::claim_prepared(&source, &prepared, claim),
        )
        .unwrap_or_else(|error| panic!("{enumerated}, {length}: {}", error.report()));
        assert_ne!(source, expanded);
        assert!(
            !expanded.contains("next_option") && !expanded.contains("<iterator option "),
            "{expanded}"
        );
        without_implicit_solve_for_claim(
            &crate::surface::claim_prepared(&expanded, &prepared, claim),
            || {
                ProgramVerificationSession::new_program_prepared(&expanded, &prepared)
                    .map(|_| ())
                    .map_err(|error| error.report())
            },
        )
        .unwrap_or_else(|error| panic!("{enumerated}, {length}: {error}\n{expanded}"));
    }
}
