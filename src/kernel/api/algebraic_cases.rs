//! Constructor exhaustion binds fields existentially in their own disjunct.
//! It does not select a case, introduce free witnesses, or grant ownership.

use super::*;

/// Checked constructor exhaustion for a well-formed symbolic algebraic value.
/// For `m: Maybe<int>`, this yields `m = None || exists x: int. m = Some(x)`.
/// Rigid type parameters cannot be inspected as enum declarations.
/// Payloads currently support signed 32/64-bit integers, pointers, and ADTs.
pub fn algebraic_constructor_cases(value: &AlgebraicTerm) -> Option<Theorem> {
    let equality = Proposition::Equal(
        Term::Algebraic(value.clone().into()),
        Term::Algebraic(value.clone().into()),
    );
    let mut variables = KernelVariableGenerator::fresh_for(0, proposition_variables(&equality));
    let cases = algebraic_constructor_case_equations(value, false, &mut || variables.next())?;
    let mut alternatives = cases
        .into_iter()
        .map(|(mut equation, binders)| {
            for (variable, sort) in binders.into_iter().rev() {
                equation = crate::kernel::quantifiers::close_exists(
                    format!("case_field_{}", variable.0),
                    variable,
                    sort,
                    &equation,
                )?;
            }
            Some(equation)
        })
        .collect::<Option<Vec<_>>>()?
        .into_iter()
        .rev();
    let last = alternatives.next()?;
    Some(Theorem::new(alternatives.fold(last, |right, left| {
        Proposition::Or(Box::new(left), Box::new(right))
    })))
}

/// Shared constructor schema checking. The caller must bind the returned
/// variables existentially or establish freshness in its elimination scope;
/// the equations alone are not theorems.
pub(in crate::kernel) fn algebraic_constructor_case_equations(
    value: &AlgebraicTerm,
    reuse_concrete_pointers: bool,
    fresh: &mut impl FnMut() -> Variable,
) -> Option<Vec<(Proposition, Vec<(Variable, Sort)>)>> {
    if value.algebraic_type.rigid || !value.is_well_formed() {
        return None;
    }
    let equality = |constructor: AlgebraicTerm| {
        Proposition::Equal(
            Term::Algebraic(value.clone().into()),
            Term::Algebraic(constructor.into()),
        )
    };
    let mut alternatives = Vec::with_capacity(value.algebraic_type.variants.len());
    let mut seen = BTreeSet::new();
    for variant in value.algebraic_type.variants.iter() {
        if !seen.insert(&variant.name) {
            return None;
        }
        let known_fields = match &value.node {
            AlgebraicTermNode::Constructor {
                variant: known,
                fields,
            } if reuse_concrete_pointers && known == &variant.name => Some(fields),
            _ => None,
        };
        let mut fields = Vec::with_capacity(variant.fields.len());
        let mut binders = Vec::with_capacity(variant.fields.len());
        for (index, field_type) in variant.fields.iter().enumerate() {
            let variable = fresh();
            let (sort, field) = match field_type {
                AlgebraicValueType::Program(program_type)
                | AlgebraicValueType::ObjectPointer(program_type, _) => {
                    let sort = match program_type {
                        ProgramType::Int32 => Sort::ProgramInt32,
                        ProgramType::Int64 => Sort::ProgramInt64,
                        // A slice binder identifies both the data pointer and
                        // the length, just as in a quantified slice value.
                        ProgramType::SlicePointer(_) => Sort::ProgramPointer(*program_type),
                        ty if ty.is_pointer() => match field_type.object_class() {
                            Some(class) => Sort::ProgramObjectPointer(*ty, class),
                            None => Sort::ProgramPointer(*ty),
                        },
                        // A Rust enum's narrower or unsigned integer field,
                        // or its `bool`, a byte.
                        ProgramType::Bool => Sort::ProgramInteger(MachineIntegerType::UInt8),
                        // A value of a Rust type parameter, or of a crate
                        // enum, is a term of its type.
                        ProgramType::Parameter(name) => Sort::Algebraic(name.algebraic_type()),
                        ty => Sort::ProgramInteger(MachineIntegerType::from_program_type(*ty)?),
                    };
                    // A match over a concrete model binds the pointer the
                    // constructor carries. Reserve the binder's ordinal as
                    // usual so later fields keep their identities.
                    let field = match known_fields.and_then(|fields| fields.get(index)) {
                        Some(AlgebraicValue::Program(value @ ProgramValue::Pointer(_))) => {
                            value.clone()
                        }
                        _ => value
                            .algebraic_type
                            .symbolic_program_field_value(
                                &variant.name,
                                index,
                                *program_type,
                                variable,
                            )
                            .with_pointer_object_class(field_type.object_class()),
                    };
                    (sort, AlgebraicValue::Program(field))
                }
                AlgebraicValueType::Integer => (
                    Sort::Integer,
                    AlgebraicValue::Integer(IntegerTerm::var(variable)),
                ),
                AlgebraicValueType::Algebraic { .. } | AlgebraicValueType::Parameter(_) => {
                    let algebraic_type = value.algebraic_type.resolve_nested_type(field_type)?;
                    if !algebraic_type.has_consistent_root_schema() {
                        return None;
                    }
                    let sort = Sort::Algebraic(algebraic_type.clone());
                    (
                        sort,
                        AlgebraicValue::Algebraic(AlgebraicTerm {
                            algebraic_type,
                            node: AlgebraicTermNode::Variable(variable),
                        }),
                    )
                }
            };
            fields.push(field);
            binders.push((variable, sort));
        }
        let constructor = AlgebraicTerm {
            algebraic_type: value.algebraic_type.clone(),
            node: AlgebraicTermNode::Constructor {
                variant: variant.name.clone(),
                fields,
            },
        };
        // The fields were constructed directly from this exact variant's
        // schema. Do not search the whole constructor family again per arm.
        alternatives.push((equality(constructor), binders));
    }
    // Refuse an empty family rather than manufacturing a theorem of false.
    (!alternatives.is_empty()).then_some(alternatives)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn datatype(name: &str, variants: Vec<AlgebraicVariantType>) -> AlgebraicType {
        let key = AlgebraicValueType::Algebraic {
            name: name.into(),
            arguments: vec![],
        };
        let variants: Arc<[AlgebraicVariantType]> = variants.into();
        AlgebraicType {
            rigid: false,
            name: name.into(),
            arguments: vec![],
            variants: variants.clone(),
            schemas: Arc::new(AlgebraicSchemas::new(BTreeMap::from([(key, variants)]))),
        }
    }

    fn tree_type() -> AlgebraicType {
        let recursive = AlgebraicValueType::Algebraic {
            name: "Tree".into(),
            arguments: vec![],
        };
        datatype(
            "Tree",
            vec![
                AlgebraicVariantType {
                    name: "Empty".into(),
                    fields: vec![],
                },
                AlgebraicVariantType {
                    name: "Node".into(),
                    fields: vec![
                        AlgebraicValueType::Program(ProgramType::Int32Pointer),
                        AlgebraicValueType::Program(ProgramType::Int32),
                        AlgebraicValueType::Parameter("T".into()),
                        recursive.clone(),
                        recursive,
                    ],
                },
            ],
        )
    }

    fn arbitrary(algebraic_type: AlgebraicType) -> AlgebraicTerm {
        AlgebraicTerm {
            algebraic_type,
            node: AlgebraicTermNode::Variable(Variable(0)),
        }
    }

    #[test]
    fn constructor_cases_bind_each_wide_pointer_as_one_value() {
        for element in [
            crate::kernel::SliceElement::UInt8,
            crate::kernel::SliceElement::Str,
        ] {
            let slice = ProgramType::SlicePointer(element);
            let value = arbitrary(datatype(
                "Wrapped",
                vec![AlgebraicVariantType {
                    name: "Wrap".into(),
                    fields: vec![AlgebraicValueType::Program(slice)],
                }],
            ));
            let theorem = algebraic_constructor_cases(&value).unwrap();
            let Proposition::Exists { sort, body, .. } = theorem.proposition() else {
                panic!("expected a slice witness")
            };
            assert_eq!(sort, &Sort::ProgramPointer(slice));
            assert!(matches!(body.as_ref(), Proposition::Equal(_, _)));
        }
    }

    #[test]
    fn constructor_cases_bind_typed_recursive_fields_without_capturing_scrutinee() {
        let value = arbitrary(tree_type());
        let theorem = algebraic_constructor_cases(&value).unwrap();
        let Proposition::Or(empty, node) = theorem.proposition() else {
            panic!("two constructors")
        };
        assert!(
            matches!(&(empty.as_ref()), Proposition::Equal(_, term_source_0 @ Term::Algebraic(_)) if matches!((term_source_0.algebraic_native(),), (Some(AlgebraicTerm { node: AlgebraicTermNode::Constructor { variant, fields }, .. }),) if variant == "Empty" && fields.is_empty()))
        );
        let mut body = node.as_ref();
        let mut binders = BTreeSet::new();
        let mut ordered_binders = Vec::new();
        let expected_sorts = [
            Sort::ProgramPointer(ProgramType::Int32Pointer),
            Sort::ProgramInt32,
            Sort::Algebraic(AlgebraicType::parameter("T".into())),
            Sort::Algebraic(value.algebraic_type.clone()),
            Sort::Algebraic(value.algebraic_type.clone()),
        ];
        for expected in expected_sorts {
            let Proposition::Exists {
                var,
                sort,
                body: inner,
                ..
            } = body
            else {
                panic!("field witness")
            };
            assert_eq!(sort, &expected);
            assert!(var.is_bound());
            assert!(binders.insert(**var));
            ordered_binders.push(*var);
            body = inner.as_ref();
        }
        let Proposition::Equal(Term::Algebraic(scrutinee), Term::Algebraic(constructor)) = body
        else {
            panic!("constructor equation")
        };
        assert!(*scrutinee == StoredAlgebraicTerm::from(value.clone()));
        assert!(
            constructor
                .old_form()
                .checked_constructor_fields()
                .is_some()
        );
        assert_eq!(
            constructor.old_form().checked_constructor_fields().unwrap(),
            &[
                AlgebraicValue::Program(symbolic_call_result(
                    ProgramType::Int32Pointer,
                    *ordered_binders[0]
                )),
                AlgebraicValue::Program(symbolic_call_result(
                    ProgramType::Int32,
                    *ordered_binders[1]
                )),
                AlgebraicValue::Algebraic(AlgebraicTerm {
                    algebraic_type: AlgebraicType::parameter("T".into()),
                    node: AlgebraicTermNode::Variable(*ordered_binders[2])
                }),
                AlgebraicValue::Algebraic(AlgebraicTerm {
                    algebraic_type: value.algebraic_type.clone(),
                    node: AlgebraicTermNode::Variable(*ordered_binders[3])
                }),
                AlgebraicValue::Algebraic(AlgebraicTerm {
                    algebraic_type: value.algebraic_type.clone(),
                    node: AlgebraicTermNode::Variable(*ordered_binders[4])
                }),
            ]
        );
        assert_eq!(
            proposition_variables(body),
            binders
                .union(&BTreeSet::from([Variable(0)]))
                .copied()
                .collect()
        );
    }

    #[test]
    fn constructor_cases_reserve_variables_inside_symbolic_matches_and_calls() {
        let ty = datatype(
            "Maybe",
            vec![
                AlgebraicVariantType {
                    name: "None".into(),
                    fields: vec![],
                },
                AlgebraicVariantType {
                    name: "Some".into(),
                    fields: vec![AlgebraicValueType::Program(ProgramType::Int32)],
                },
            ],
        );
        let variable = |id| AlgebraicTerm {
            algebraic_type: ty.clone(),
            node: AlgebraicTermNode::Variable(Variable(id)),
        };
        let value = AlgebraicTerm {
            algebraic_type: ty.clone(),
            node: AlgebraicTermNode::Match {
                scrutinee: Box::new(variable(0)),
                arms: vec![
                    AlgebraicResultMatchArm {
                        binding_names: Default::default(),
                        variant: "None".into(),
                        bindings: vec![],
                        body: variable(1),
                    },
                    AlgebraicResultMatchArm {
                        binding_names: Default::default(),
                        variant: "Some".into(),
                        bindings: vec![AlgebraicValue::Program(symbolic_call_result(
                            ProgramType::Int32,
                            Variable(2),
                        ))],
                        body: AlgebraicTerm {
                            algebraic_type: ty.clone(),
                            node: AlgebraicTermNode::PureFunctionApplication {
                                name: "opaque".into(),
                                arguments: vec![
                                    PureFunctionArgument::algebraic(variable(3)),
                                    PureFunctionArgument::Value(symbolic_call_result(
                                        ProgramType::Int32Pointer,
                                        Variable(4),
                                    )),
                                    PureFunctionArgument::Value(symbolic_call_result(
                                        ProgramType::Int32,
                                        Variable(5),
                                    )),
                                ],
                            },
                        },
                    },
                ],
            },
        };
        let equality = Proposition::Equal(
            Term::Algebraic(value.clone().into()),
            Term::Algebraic(value.clone().into()),
        );
        assert_eq!(
            proposition_variables(&equality),
            (0..6).map(Variable).collect()
        );
        let theorem = algebraic_constructor_cases(&value).unwrap();
        let Proposition::Or(_, some) = theorem.proposition() else {
            panic!("two cases")
        };
        let Proposition::Exists { var, body, .. } = some.as_ref() else {
            panic!("bound payload")
        };
        assert!(var.is_bound());
        let Proposition::Equal(Term::Algebraic(original), _) = body.as_ref() else {
            panic!("equation")
        };
        // Exhaustion preserves the expression, including its unknown match.
        assert!(*original == StoredAlgebraicTerm::from(value.clone()));
        let mut incomplete_match = value.clone();
        let AlgebraicTermNode::Match { arms, .. } = &mut incomplete_match.node else {
            unreachable!()
        };
        arms.pop();
        assert!(algebraic_constructor_cases(&incomplete_match).is_none());
    }

    #[test]
    fn constructor_cases_reject_rigid_types_and_malformed_terms() {
        assert!(
            algebraic_constructor_cases(&arbitrary(AlgebraicType::parameter("T".into()))).is_none()
        );
        let malformed = AlgebraicTerm {
            algebraic_type: tree_type(),
            node: AlgebraicTermNode::Constructor {
                variant: "Node".into(),
                fields: vec![],
            },
        };
        assert!(algebraic_constructor_cases(&malformed).is_none());
        let mut inconsistent = tree_type();
        inconsistent.variants = vec![AlgebraicVariantType {
            name: "Forged".into(),
            fields: vec![],
        }]
        .into();
        assert!(algebraic_constructor_cases(&arbitrary(inconsistent)).is_none());
        // Keeping a legitimate constructor but dropping another reachable
        // constructor must not manufacture an exhaustive singleton theorem.
        let mut truncated = tree_type();
        truncated.variants = vec![truncated.variants[0].clone()].into();
        assert!(algebraic_constructor_cases(&arbitrary(truncated)).is_none());
    }

    #[test]
    fn constructor_cases_reject_empty_duplicate_and_unsupported_schemas() {
        let variant = AlgebraicVariantType {
            name: "Unit".into(),
            fields: vec![],
        };
        for ty in [
            datatype("Empty", vec![]),
            datatype("Duplicate", vec![variant.clone(), variant]),
            datatype(
                "Unsupported",
                vec![AlgebraicVariantType {
                    name: "Value".into(),
                    fields: vec![AlgebraicValueType::Program(ProgramType::Void)],
                }],
            ),
        ] {
            assert!(algebraic_constructor_cases(&arbitrary(ty)).is_none());
        }
    }

    #[test]
    fn constructor_cases_reject_unresolved_and_ungrounded_recursive_fields() {
        let reference = |name: &str| AlgebraicValueType::Algebraic {
            name: name.into(),
            arguments: vec![],
        };
        let missing = datatype(
            "Bad",
            vec![
                AlgebraicVariantType {
                    name: "Empty".into(),
                    fields: vec![],
                },
                AlgebraicVariantType {
                    name: "Node".into(),
                    fields: vec![reference("Missing")],
                },
            ],
        );
        assert!(algebraic_constructor_cases(&arbitrary(missing)).is_none());
        let infinite = datatype(
            "Infinite",
            vec![AlgebraicVariantType {
                name: "Again".into(),
                fields: vec![reference("Infinite")],
            }],
        );
        assert!(algebraic_constructor_cases(&arbitrary(infinite)).is_none());
    }

    #[test]
    fn constructor_cases_reject_wrong_payload_types_and_foreign_constructors() {
        let ty = datatype(
            "Cell",
            vec![AlgebraicVariantType {
                name: "Cell".into(),
                fields: vec![AlgebraicValueType::Program(ProgramType::Int32)],
            }],
        );
        for (variant, fields) in [
            (
                "Cell",
                vec![AlgebraicValue::Program(symbolic_call_result(
                    ProgramType::Int32Pointer,
                    Variable(0),
                ))],
            ),
            ("Other", vec![AlgebraicValue::Program(int32(0))]),
            (
                "Cell",
                vec![
                    AlgebraicValue::Program(int32(0)),
                    AlgebraicValue::Program(int32(1)),
                ],
            ),
        ] {
            assert!(
                algebraic_constructor_cases(&AlgebraicTerm {
                    algebraic_type: ty.clone(),
                    node: AlgebraicTermNode::Constructor {
                        variant: variant.into(),
                        fields
                    }
                })
                .is_none()
            );
        }
    }

    #[test]
    fn constructor_cases_cover_the_entire_declared_family() {
        for width in [1, 3, 16, 64] {
            let ty = datatype(
                "Wide",
                (0..width)
                    .map(|i| AlgebraicVariantType {
                        name: format!("V{i}"),
                        fields: vec![],
                    })
                    .collect(),
            );
            let theorem = algebraic_constructor_cases(&arbitrary(ty)).unwrap();
            let mut remaining = theorem.proposition();
            for i in 0..width {
                let arm = if i + 1 == width {
                    remaining
                } else {
                    let Proposition::Or(left, right) = remaining else {
                        panic!("missing alternative")
                    };
                    remaining = right;
                    left
                };
                assert!(
                    matches!(&(arm), Proposition::Equal(_, term_source_0 @ Term::Algebraic(_)) if matches!((term_source_0.algebraic_native(),), (Some(AlgebraicTerm { node: AlgebraicTermNode::Constructor { variant, fields }, .. }),) if variant == &format!("V{i}") && fields.is_empty()))
                );
            }
        }
    }

    #[test]
    fn constructor_cases_preserve_generic_instantiation_in_recursive_tails() {
        for item in [
            AlgebraicValueType::Parameter("T".into()),
            AlgebraicValueType::Program(ProgramType::Int32),
            AlgebraicValueType::Program(ProgramType::Int64),
            AlgebraicValueType::Program(ProgramType::VoidPointer),
        ] {
            let key = AlgebraicValueType::Algebraic {
                name: "List".into(),
                arguments: vec![item.clone()],
            };
            let variants: Arc<[AlgebraicVariantType]> = vec![
                AlgebraicVariantType {
                    name: "Nil".into(),
                    fields: vec![],
                },
                AlgebraicVariantType {
                    name: "Cons".into(),
                    fields: vec![item.clone(), key.clone()],
                },
            ]
            .into();
            let ty = AlgebraicType {
                rigid: false,
                name: "List".into(),
                arguments: vec![item.clone()],
                variants: variants.clone(),
                schemas: Arc::new(AlgebraicSchemas::new(BTreeMap::from([(key, variants)]))),
            };
            let value = arbitrary(ty);
            let theorem = algebraic_constructor_cases(&value).unwrap();
            assert_eq!(theorem, algebraic_constructor_cases(&value).unwrap());
            let Proposition::Or(_, cons) = theorem.proposition() else {
                panic!("list constructors")
            };
            let Proposition::Exists {
                sort: head_sort,
                body,
                ..
            } = cons.as_ref()
            else {
                panic!("head")
            };
            let expected = match item {
                AlgebraicValueType::Parameter(name) => {
                    Sort::Algebraic(AlgebraicType::parameter(name))
                }
                AlgebraicValueType::Program(ProgramType::Int32) => Sort::ProgramInt32,
                AlgebraicValueType::Program(ProgramType::Int64) => Sort::ProgramInt64,
                AlgebraicValueType::Program(ProgramType::VoidPointer) => {
                    Sort::ProgramPointer(ProgramType::VoidPointer)
                }
                _ => unreachable!(),
            };
            assert_eq!(head_sort, &expected);
            let Proposition::Exists {
                sort: tail_sort,
                body,
                ..
            } = body.as_ref()
            else {
                panic!("tail")
            };
            assert_eq!(tail_sort, &Sort::Algebraic(value.algebraic_type.clone()));
            let Proposition::Equal(_, Term::Algebraic(constructor)) = body.as_ref() else {
                panic!("constructor")
            };
            assert!(
                constructor
                    .old_form()
                    .checked_constructor_fields()
                    .is_some()
            );
        }
    }
}
