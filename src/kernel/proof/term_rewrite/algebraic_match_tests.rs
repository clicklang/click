use super::*;
use crate::kernel::{CompareRelation, MachineIntegerType};

pub(super) fn tree_type() -> AlgebraicType {
    let key = AlgebraicValueType::Algebraic {
        name: "Tree".into(),
        arguments: vec![],
    };
    let variants: std::sync::Arc<[AlgebraicVariantType]> = vec![
        AlgebraicVariantType {
            name: "Empty".into(),
            fields: vec![],
        },
        AlgebraicVariantType {
            name: "Pair".into(),
            fields: vec![key.clone(), key.clone()],
        },
    ]
    .into();
    AlgebraicType {
        rigid: false,
        name: "Tree".into(),
        arguments: vec![],
        variants: variants.clone(),
        schemas: std::sync::Arc::new(AlgebraicSchemas::new(BTreeMap::from([(key, variants)]))),
    }
}
#[test]
fn algebraic_equality_preserves_read_points_and_pointer_occurrences() {
    let _session = VerificationSession::enter();
    let ty = tree_type();
    let point = ProgramPoint::at(&crate::kernel::intern_memory(SymbolicMemory::new()));
    let a = Address::symbolic(Variable(9931));
    let b = Address::symbolic(Variable(9932));
    let read = |address: &Address| {
        KernelTerm::algebraic_read(ty.clone(), point.clone(), address.shared().clone())
    };
    let left = read(&a);
    let pair = KernelConstructor {
        algebraic_type: ty.clone(),
        variant: "Pair".into(),
        fields: vec![left.clone(), read(&b)],
    }
    .into_term();
    let equality = KernelTerm::algebraic_equal_raw([pair, left]);
    let fact = Proposition::condition_is(StoredConditionTerm::from_root(equality).unwrap(), true);
    assert_eq!(
        proposition_pointer_terms(&fact),
        [a.clone(), b.clone(), a.clone()]
    );
    let mut collector = IntegerSubstitutionVariableCollector::checked();
    collector.collect_read_terms();
    collector.collect(&fact);
    let reads = collector.take_read_terms().collect::<Vec<_>>();
    assert_eq!(reads.len(), 2);
    for address in [&a, &b] {
        assert!(reads.contains(&AlgebraicTermNode::memory_load_carrier(
            &point, address, &ty
        )));
    }
}

fn value(node: AlgebraicTermNode) -> AlgebraicTerm {
    AlgebraicTerm {
        algebraic_type: tree_type(),
        node,
    }
}
fn var(id: u64) -> AlgebraicTerm {
    value(AlgebraicTermNode::Variable(Variable(id)))
}
fn empty() -> AlgebraicTerm {
    value(AlgebraicTermNode::Constructor {
        variant: "Empty".into(),
        fields: vec![],
    })
}
fn pair(a: AlgebraicTerm, b: AlgebraicTerm) -> AlgebraicTerm {
    value(AlgebraicTermNode::Constructor {
        variant: "Pair".into(),
        fields: vec![AlgebraicValue::Algebraic(a), AlgebraicValue::Algebraic(b)],
    })
}
fn select(scrutinee: AlgebraicTerm, a: u64, b: u64, body: AlgebraicTerm) -> AlgebraicTerm {
    value(AlgebraicTermNode::Match {
        scrutinee: Box::new(scrutinee),
        arms: vec![
            AlgebraicResultMatchArm {
                binding_names: Default::default(),
                variant: "Empty".into(),
                bindings: vec![],
                body: empty(),
            },
            AlgebraicResultMatchArm {
                binding_names: Default::default(),
                variant: "Pair".into(),
                bindings: vec![
                    AlgebraicValue::Algebraic(var(a)),
                    AlgebraicValue::Algebraic(var(b)),
                ],
                body,
            },
        ],
    })
}
fn normalizes(a: AlgebraicTerm, b: AlgebraicTerm) -> bool {
    crate::kernel::proof::fact_reasoning::normalizes_context_free(&Proposition::Equal(
        Term::Algebraic(a.into()),
        Term::Algebraic(b.into()),
    ))
}

#[test]
fn algebraic_match_normalization_substitutes_simultaneously_and_reduces_nested_matches() {
    let input = select(pair(var(2), empty()), 1, 2, pair(var(1), var(2)));
    assert!(normalizes(input.clone(), pair(var(2), empty())));
    assert!(!normalizes(input, pair(empty(), empty())));
    let inner = select(var(1), 3, 4, var(3));
    let nested = select(pair(pair(var(9), empty()), empty()), 1, 2, inner);
    assert!(normalizes(nested, var(9)));
    assert!(!normalizes(select(var(9), 1, 2, var(1)), empty()));
}

#[test]
fn algebraic_match_normalization_avoids_capturing_a_field_under_a_nested_binder() {
    let inner = select(var(8), 3, 4, pair(var(1), var(3)));
    let input = select(pair(var(3), empty()), 1, 2, inner);
    let reduced = TermRewrite::normalize_algebraic(&input.into())
        .unwrap()
        .into_native_compat();
    let AlgebraicTermNode::Match { arms, .. } = reduced.node else {
        panic!("symbolic match must remain")
    };
    let arm = &arms[1];
    assert_ne!(arm.bindings[0], AlgebraicValue::Algebraic(var(3)));
    let AlgebraicTermNode::Constructor { fields, .. } = &arm.body.node else {
        panic!("expected pair")
    };
    assert_eq!(fields[0], AlgebraicValue::Algebraic(var(3)));
    assert_eq!(fields[1], arm.bindings[0]);
}

#[test]
fn algebraic_match_normalization_refuses_malformed_matches() {
    let valid = select(pair(empty(), empty()), 1, 2, var(1));
    for mutation in 0..6 {
        let mut malformed = valid.clone();
        let AlgebraicTermNode::Match { scrutinee, arms } = &mut malformed.node else {
            unreachable!()
        };
        match mutation {
            0 => {
                arms.pop();
            }
            1 => {
                arms[0].variant = "Pair".into();
            }
            2 => {
                arms[1].bindings.pop();
            }
            3 => {
                arms[1].bindings[1] = arms[1].bindings[0].clone();
            }
            4 => {
                arms[1].bindings[0] = AlgebraicValue::Algebraic(empty());
            }
            5 => {
                let AlgebraicTermNode::Constructor { fields, .. } = &mut scrutinee.node else {
                    unreachable!()
                };
                fields.pop();
            }
            _ => unreachable!(),
        }
        assert!(
            TermRewrite::normalize_algebraic(&malformed.clone().into()).is_none(),
            "mutation {mutation}"
        );
        assert!(!normalizes(malformed, empty()), "mutation {mutation}");
    }
}

#[test]
fn algebraic_match_normalization_work_scales_with_the_selected_expression() {
    let matched = select(pair(empty(), empty()), 1, 2, var(1));
    let mut one = TermRewrite::empty();
    assert_eq!(one.algebraic(&matched), empty());
    assert!(one.refusal().is_none());
    for size in [16, 64, 256, 1024] {
        let input = value(AlgebraicTermNode::PureFunctionApplication {
            name: "opaque".into(),
            arguments: vec![PureFunctionArgument::algebraic(matched.clone()); size],
        });
        let mut rewrite = TermRewrite::empty();
        let reduced = rewrite.algebraic(&input);
        assert!(rewrite.refusal().is_none());
        assert_eq!(rewrite.visits, 1 + size * one.visits);
        let AlgebraicTermNode::PureFunctionApplication { arguments, .. } = reduced.node else {
            panic!("function must stay opaque")
        };
        assert!(
            arguments
                .iter()
                .all(|arg| arg == &PureFunctionArgument::algebraic(empty()))
        );
    }
}

#[test]
fn algebraic_match_normalization_substitutes_integer_fields() {
    let key = AlgebraicValueType::Algebraic {
        name: "Box".into(),
        arguments: vec![],
    };
    let variants: std::sync::Arc<[AlgebraicVariantType]> = vec![AlgebraicVariantType {
        name: "Box".into(),
        fields: vec![AlgebraicValueType::Integer],
    }]
    .into();
    let ty = AlgebraicType {
        rigid: false,
        name: "Box".into(),
        arguments: vec![],
        variants: variants.clone(),
        schemas: std::sync::Arc::new(AlgebraicSchemas::new(BTreeMap::from([(key, variants)]))),
    };
    let boxed = |field| AlgebraicTerm {
        algebraic_type: ty.clone(),
        node: AlgebraicTermNode::Constructor {
            variant: "Box".into(),
            fields: vec![AlgebraicValue::Integer(field)],
        },
    };
    let expected = boxed(IntegerTerm::Variable(Variable(7)));
    let input = AlgebraicTerm {
        algebraic_type: ty.clone(),
        node: AlgebraicTermNode::Match {
            scrutinee: Box::new(expected.clone()),
            arms: vec![AlgebraicResultMatchArm {
                binding_names: Default::default(),
                variant: "Box".into(),
                bindings: vec![AlgebraicValue::Integer(IntegerTerm::Variable(Variable(1)))],
                body: boxed(IntegerTerm::Variable(Variable(1))),
            }],
        },
    };
    assert!(normalizes(input.clone(), expected));
    assert!(!normalizes(
        input,
        boxed(IntegerTerm::Variable(Variable(8)))
    ));
}

#[test]
fn algebraic_conditional_is_one_branch_once_its_condition_is_decided() {
    let condition = crate::kernel::StoredConditionTerm::from_written_machine_comparison(
        MachineIntegerType::Int32,
        CompareRelation::Equal,
        [
            crate::kernel::MachineOperandView::Old(&OldMachineTerm::var(Variable(7))),
            crate::kernel::MachineOperandView::Old(&OldMachineTerm::constant(0)),
        ],
    );
    // The smart constructor never builds a decided or branch-equal conditional.
    assert_eq!(
        AlgebraicTerm::if_then_else_stored(
            crate::kernel::StoredConditionTerm::constant(true),
            empty(),
            var(1)
        ),
        empty()
    );
    assert_eq!(
        AlgebraicTerm::if_then_else_stored(condition.clone(), var(1), var(1)),
        var(1)
    );
    let conditional = AlgebraicTerm::if_then_else_stored(condition, empty(), pair(var(1), var(2)));
    assert!(matches!(conditional.node, AlgebraicTermNode::If { .. }));
    // Substituting the compared variable decides the condition, and the
    // rewrite leaves the selected branch.
    let variable = OldMachineTerm::var(Variable(7));
    let (zero_value, one_value) = (OldMachineTerm::constant(0), OldMachineTerm::constant(1));
    let variable_root = crate::kernel::proof::term_rewrite::written_source_root(&variable);
    let zero_value_replacement =
        crate::kernel::proof::term_rewrite::written_replacement_root(&zero_value);
    let mut zero = TermRewrite::for_bits(&variable_root, &zero_value_replacement);
    assert_eq!(zero.algebraic(&conditional), empty());
    let variable_root = crate::kernel::proof::term_rewrite::written_source_root(&variable);
    let one_value_replacement =
        crate::kernel::proof::term_rewrite::written_replacement_root(&one_value);
    let mut one = TermRewrite::for_bits(&variable_root, &one_value_replacement);
    assert_eq!(one.algebraic(&conditional), pair(var(1), var(2)));
    assert!(!normalizes(conditional.clone(), empty()));
    assert!(normalizes(conditional.clone(), conditional));
}

#[test]
fn retained_algebraic_match_transport_preserves_capture_and_arm_order() {
    let native = select(var(10), 2, 3, pair(var(1), var(2)));
    let common = KernelMatch::import_algebraic(&mut KernelTermImport::default(), &native).unwrap();
    let c = BTreeMap::new();
    let integer = BTreeMap::new();
    let algebraic = BTreeMap::from([(Variable(1), var(2))]);
    let mut old = TermRewrite::for_typed_variables(&c, &integer, &algebraic);
    let expected = old.algebraic(&native);
    assert_eq!(old.refusal(), None);
    let mut new = TermRewrite::for_typed_variables(&c, &integer, &algebraic);
    let actual = new.retained_match(&common).unwrap();
    assert_eq!(
        KernelTermExport::default()
            .algebraic(&actual.into_term())
            .unwrap(),
        expected
    );
    assert!(new.scope.algebraic.is_empty());
}

#[test]
fn common_match_constructor_reduction_preserves_typed_substitution_and_refusals() {
    let cases = [
        select(pair(var(2), empty()), 1, 2, pair(var(1), var(2))),
        select(
            pair(var(3), empty()),
            1,
            2,
            select(var(8), 3, 4, pair(var(1), var(3))),
        ),
        select(var(9), 1, 2, var(1)),
    ];
    for native in cases {
        let common =
            KernelMatch::import_algebraic(&mut KernelTermImport::default(), &native).unwrap();
        let AlgebraicTermNode::Match { scrutinee, arms } = &native.node else {
            unreachable!()
        };
        let mut old = TermRewrite::empty();
        let expected = old.rewrite_algebraic_match_iota(scrutinee, arms);
        assert_eq!(old.refusal(), None);
        let mut rewrite = TermRewrite::empty();
        let actual = rewrite.reduce_retained_match(&common).unwrap();
        let actual = actual.map(|term| {
            let PureFunctionArgument::Algebraic(value) =
                KernelTermExport::default().argument(&term).unwrap()
            else {
                panic!("algebraic result")
            };
            value.into_old_form()
        });
        assert_eq!(actual, expected);
    }
    let mut invalid = select(pair(var(2), empty()), 1, 1, var(1));
    let common = KernelMatch::import_algebraic(&mut KernelTermImport::default(), &invalid).unwrap();
    assert!(
        TermRewrite::empty()
            .reduce_retained_match(&common)
            .unwrap()
            .is_none()
    );
    let AlgebraicTermNode::Match { scrutinee, .. } = &mut invalid.node else {
        unreachable!()
    };
    let AlgebraicTermNode::Constructor { fields, .. } = &mut scrutinee.node else {
        unreachable!()
    };
    fields.pop();
    let common = KernelMatch::import_algebraic(&mut KernelTermImport::default(), &invalid).unwrap();
    assert!(
        TermRewrite::empty()
            .reduce_retained_match(&common)
            .unwrap()
            .is_none()
    );
}
