use super::*;
use crate::kernel::VerificationSession;
use crate::kernel::effective_type::{CAccessClass, CStructClass};

fn class() -> CAccessClass {
    CAccessClass::Struct(CStructClass::opaque("node"))
}
fn value(index: u64) -> ProgramValue {
    ProgramValue::typed_pointer(
        Address::symbolic(Variable(index)),
        ProgramType::Int32Pointer,
    )
}
fn clause(value: ProgramValue) -> SpecProposition {
    SpecProposition::Comparison {
        left: SpecExpression::PureFunctionApplication {
            name: "typed".into(),
            result_type: ProgramType::Int32,
            pointer_result: None,
            result_object_class: None,
            arguments: vec![SpecPureFunctionArgument::ObjectPointer {
                argument: Box::new(SpecPureFunctionArgument::Value(SpecExpression::value(
                    value,
                ))),
                object_class: class(),
            }],
        },
        operator: ComparisonOperator::Equal,
        right: SpecExpression::value(ProgramValue::Int32(OldMachineTerm::constant(1))),
    }
}
fn lower(
    source: &SpecProposition,
    context: &PureFactContext,
    held: bool,
) -> Vec<SpecPropositionPath> {
    let mut budget = ExecutionBudget::beside_live_state();
    let state = ExecutionState::new();
    if held {
        lower_held_resource_body_clause(&state, source, context, &BTreeMap::new(), &mut budget)
    } else {
        lower_spec_proposition_at_state_with_algebraic_bindings(
            &state,
            source,
            None,
            context,
            &BTreeMap::new(),
            &mut budget,
        )
    }
    .unwrap()
}
/// Lowering keeps the call without type evidence; the one path owes
/// `is_a<node>(p)` instead of being dropped.
fn owes_call_domain(paths: &[SpecPropositionPath]) -> bool {
    let [path] = paths else { return false };
    path.obligations.len() == 1
        && crate::kernel::object_types::is_checked_call_type_fact(path.obligations[0].proposition())
}
#[test]
fn held_call_domains_are_explicit_and_scoped() {
    let _session = VerificationSession::enter();
    let source = clause(value(945_001));
    let parent = PureFactContext::new();
    assert!(owes_call_domain(&lower(&source, &parent, false)));
    let paths = lower(&source, &parent, true);
    let [path] = paths.as_slice() else {
        panic!("one selected body path expected")
    };
    let receipts: Vec<_> = path
        .facts
        .iter()
        .map(|fact| {
            assert!(fact.is_certified());
            fact.proposition().clone()
        })
        .collect();
    assert_eq!(receipts.len(), 1);
    let opened = parent.clone().assume_proposition(receipts[0].clone());
    let discharged = lower(&source, &opened, false);
    assert_eq!(discharged.len(), 1);
    assert!(discharged[0].obligations.is_empty());
    assert!(owes_call_domain(&lower(&source, &parent, false)));
    assert!(owes_call_domain(&lower(
        &clause(value(945_002)),
        &opened,
        false
    )));
}
#[test]
fn held_call_domains_do_not_replace_incompatible_positive_evidence() {
    let _session = VerificationSession::enter();
    let source = clause(
        value(945_003)
            .with_pointer_object_class(Some(CAccessClass::Struct(CStructClass::opaque("other")))),
    );
    assert!(lower(&source, &PureFactContext::new(), true).is_empty());
}

#[cfg(test)]
#[path = "../../scaling_tests/kernel/spec/resource_call_type_tests.rs"]
mod scaling_tests;

fn constructor_clause(payload: ProgramValue) -> SpecProposition {
    use std::sync::Arc;
    let variants: Arc<[AlgebraicVariantType]> = vec![AlgebraicVariantType {
        name: "At".into(),
        fields: vec![AlgebraicValueType::ObjectPointer(
            ProgramType::Int32Pointer,
            class(),
        )],
    }]
    .into();
    let ty = AlgebraicType {
        rigid: false,
        name: "Ref".into(),
        arguments: vec![],
        variants: variants.clone(),
        schemas: Arc::new(AlgebraicSchemas::new(BTreeMap::from([(
            AlgebraicValueType::Algebraic {
                name: "Ref".into(),
                arguments: vec![],
            },
            variants,
        )]))),
    };
    let constructor = SpecAlgebraicExpression {
        algebraic_type: ty,
        node: SpecAlgebraicExpressionNode::Constructor {
            variant: "At".into(),
            fields: vec![SpecAlgebraicValue::Program(SpecExpression::value(payload))],
        },
    };
    SpecProposition::AlgebraicComparison {
        left: SpecAlgebraicExpression {
            algebraic_type: constructor.algebraic_type.clone(),
            node: SpecAlgebraicExpressionNode::Variable(Variable(945_099)),
        },
        equal: true,
        right: constructor,
    }
}

#[test]
fn held_constructor_domains_are_scoped_and_require_compatible_evidence() {
    let _session = VerificationSession::enter();
    let source = constructor_clause(value(945_011));
    let parent = PureFactContext::new();
    assert!(owes_call_domain(&lower(&source, &parent, false)));
    let paths = lower(&source, &parent, true);
    assert_eq!(paths.len(), 1);
    let receipts: Vec<_> = paths[0]
        .facts
        .iter()
        .map(|fact| {
            assert!(fact.is_certified());
            fact.proposition().clone()
        })
        .collect();
    assert!(!receipts.is_empty());
    let mut opened = parent.clone();
    for receipt in &receipts {
        opened = opened.assume_proposition(receipt.clone());
    }
    let discharged = lower(&source, &opened, false);
    assert_eq!(discharged.len(), 1);
    assert!(discharged[0].obligations.is_empty());
    assert!(owes_call_domain(&lower(&source, &parent, false)));
    assert!(owes_call_domain(&lower(
        &constructor_clause(value(945_012)),
        &opened,
        false
    )));
    let wrong = value(945_011)
        .with_pointer_object_class(Some(CAccessClass::Struct(CStructClass::opaque("other"))));
    assert!(lower(&constructor_clause(wrong), &parent, true).is_empty());
}
