//! An equality between an algebraic `if` and a constructor decides the
//! condition when one branch applies a different constructor.

use super::*;
use crate::kernel::{CompareRelation, MachineIntegerType};

pub(super) fn option_type() -> AlgebraicType {
    let key = AlgebraicValueType::Algebraic {
        name: "Option".into(),
        arguments: vec![],
    };
    let variants: std::sync::Arc<[AlgebraicVariantType]> = vec![
        AlgebraicVariantType {
            name: "None".into(),
            fields: vec![],
        },
        AlgebraicVariantType {
            name: "Some".into(),
            fields: vec![AlgebraicValueType::Program(ProgramType::UInt32)],
        },
    ]
    .into();
    AlgebraicType {
        rigid: false,
        name: "Option".into(),
        arguments: vec![],
        variants: variants.clone(),
        schemas: std::sync::Arc::new(AlgebraicSchemas::new(BTreeMap::from([(key, variants)]))),
    }
}
fn term(node: AlgebraicTermNode) -> AlgebraicTerm {
    AlgebraicTerm {
        algebraic_type: option_type(),
        node,
    }
}
fn none() -> AlgebraicTerm {
    term(AlgebraicTermNode::Constructor {
        variant: "None".into(),
        fields: vec![],
    })
}
pub(super) fn some(variable: u64) -> AlgebraicTerm {
    term(AlgebraicTermNode::Constructor {
        variant: "Some".into(),
        fields: vec![AlgebraicValue::Program(ProgramValue::UInt32(
            crate::kernel::RetainedUInt32::from_written_word(OldMachineTerm::var(Variable(
                variable,
            ))),
        ))],
    })
}
pub(super) fn tag(variable: u64) -> crate::kernel::StoredConditionTerm {
    crate::kernel::StoredConditionTerm::from_written_machine_comparison(
        MachineIntegerType::Int32,
        CompareRelation::Equal,
        [
            crate::kernel::MachineOperandView::Old(&OldMachineTerm::var(Variable(variable))),
            crate::kernel::MachineOperandView::Old(&OldMachineTerm::constant(0)),
        ],
    )
}
/// `if tag == 0 { None } else { Some(payload) }`, a Rust option's view.
pub(super) fn view(tag_variable: u64, payload: u64) -> AlgebraicTerm {
    term(AlgebraicTermNode::If {
        condition: tag(tag_variable),
        then_term: Box::new(none()),
        else_term: Box::new(some(payload)),
    })
}
pub(super) fn equal(left: AlgebraicTerm, right: AlgebraicTerm) -> Proposition {
    Proposition::Equal(Term::Algebraic(left.into()), Term::Algebraic(right.into()))
}
fn values_equal(left: u64, right: u64) -> crate::kernel::StoredConditionTerm {
    crate::kernel::StoredConditionTerm::from_written_machine_comparison(
        MachineIntegerType::Int32,
        CompareRelation::Equal,
        [
            crate::kernel::MachineOperandView::Old(&OldMachineTerm::var(Variable(left))),
            crate::kernel::MachineOperandView::Old(&OldMachineTerm::var(Variable(right))),
        ],
    )
}

#[test]
fn an_if_equal_to_the_other_branchs_constructor_decides_its_condition() {
    let context = PureFactContext::new().assume_proposition(equal(view(1, 2), some(3)));
    assert_eq!(
        context.decide_boolean_operand(tag(1).producer_view()),
        Some(false)
    );
    assert_eq!(
        context.decide_boolean_operand(values_equal(2, 3).producer_view()),
        Some(true)
    );
    let mirrored = PureFactContext::new().assume_proposition(equal(none(), view(1, 2)));
    assert_eq!(
        mirrored.decide_boolean_operand(tag(1).producer_view()),
        Some(true)
    );
}

#[test]
fn an_if_whose_branches_share_the_constructor_decides_nothing() {
    let both = term(AlgebraicTermNode::If {
        condition: tag(1),
        then_term: Box::new(some(4)),
        else_term: Box::new(some(2)),
    });
    let context = PureFactContext::new().assume_proposition(equal(both, some(3)));
    assert_eq!(context.decide_boolean_operand(tag(1).producer_view()), None);
}

#[test]
fn a_later_fact_reads_a_decided_conditional_at_its_branch() {
    let context = PureFactContext::new()
        .assume_proposition(equal(view(1, 2), some(3)))
        .assume_proposition(equal(
            term(AlgebraicTermNode::Variable(Variable(5))),
            view(1, 2),
        ));
    assert!(context.pure_facts().contains(&equal(
        term(AlgebraicTermNode::Variable(Variable(5))),
        some(2)
    )));
}

#[test]
fn decided_overflow_guard_reads_its_selected_branch_without_export() {
    let _session = crate::kernel::VerificationSession::enter();
    let guard = StoredConditionTerm::signed_add_overflows(
        OldMachineTerm::var(Variable(985206)),
        OldMachineTerm::var(Variable(985207)),
    );
    let view = term(AlgebraicTermNode::If {
        condition: guard.clone(),
        then_term: Box::new(none()),
        else_term: Box::new(some(985208)),
    });
    let context = PureFactContext::new().assume_proposition(equal(view.clone(), some(985208)));
    let result = term(AlgebraicTermNode::Variable(Variable(985209)));
    assert_eq!(
        context.reduce_by_decided_conditions(&equal(result.clone(), view)),
        Some(equal(result, some(985208)))
    );
}

/// The same equality decides alike from written inputs and from shared
/// roots: the conditional and the constructor are read from their top nodes.
#[test]
fn shared_conditional_constructor_equalities_decide_like_written_ones() {
    let _session = crate::kernel::VerificationSession::enter();
    let shared = |term: &AlgebraicTerm| {
        Term::Algebraic(
            crate::kernel::StoredAlgebraicTerm::from_root(
                KernelTermImport::for_exact_field_inputs().algebraic(term),
            )
            .expect("algebraic root"),
        )
    };
    let (conditional, constructor) = (view(985_220, 985_221), some(985_222));
    let written = decided_algebraic_if(&equal(conditional.clone(), constructor.clone()))
        .expect("decided from written inputs");
    let rooted = decided_algebraic_if(&Proposition::Equal(
        shared(&conditional),
        shared(&constructor),
    ))
    .expect("decided from shared roots");
    assert_eq!(written, rooted);
    assert!(!rooted.1);
    assert_eq!(
        decided_algebraic_if(&Proposition::Equal(shared(&constructor), shared(&none()))),
        None
    );
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/assumptions/decided_algebraic_if_tests.rs");
}

#[test]
fn decided_machine_guard_preserves_its_stored_comparison() {
    let _session = crate::kernel::VerificationSession::enter();
    let guard = StoredConditionTerm::signed_less_than(
        OldMachineTerm::var(Variable(985210)),
        OldMachineTerm::var(Variable(985211)),
    );
    let view = term(AlgebraicTermNode::If {
        condition: guard.clone(),
        then_term: Box::new(none()),
        else_term: Box::new(some(985212)),
    });
    let context = PureFactContext::new().assume_proposition(equal(view.clone(), some(985212)));
    let result = term(AlgebraicTermNode::Variable(Variable(985213)));
    assert_eq!(
        context.reduce_by_decided_conditions(&equal(result.clone(), view)),
        Some(equal(result, some(985212)))
    );
}

#[test]
fn decided_native_guards_reduce_shared_remainders_without_export() {
    use crate::kernel::{
        IntegerTerm, KernelTermExport, KernelTermImport, SharedMachineIntegerTerm,
    };
    let _session = crate::kernel::VerificationSession::enter();
    let ty = MachineIntegerType::UInt64;
    let n = OldMachineTerm::uint64_add(
        OldMachineTerm::var(Variable(985201)),
        OldMachineTerm::var(Variable(985202)),
    );
    let guard =
        StoredConditionTerm::uint64_less_than(n.clone(), OldMachineTerm::uint64_constant(5));
    let selected = term(AlgebraicTermNode::If {
        condition: guard,
        then_term: none().into(),
        else_term: some(985203).into(),
    });
    let context = PureFactContext::new().assume_proposition(equal(selected, none()));
    let observe = |native| {
        IntegerTerm::Machine(
            SharedMachineIntegerTerm::from_shared(
                ty,
                KernelTermImport::default()
                    .machine_arithmetic(ty, &native)
                    .unwrap(),
            )
            .unwrap(),
        )
    };
    let proposition = Proposition::condition_is(
        crate::kernel::IntegerComparisonOperator::Equal.condition(
            observe(OldMachineTerm::uint64_remainder(
                n.clone(),
                OldMachineTerm::uint64_constant(5),
            )),
            IntegerTerm::constant_i64(0),
        ),
        true,
    );
    let expected = Proposition::condition_is(
        crate::kernel::IntegerComparisonOperator::Equal
            .condition(observe(n), IntegerTerm::constant_i64(0)),
        true,
    );
    let exports = KernelTermExport::machine_export_count();
    assert_eq!(
        context.reduce_by_decided_conditions(&proposition),
        Some(expected)
    );
    let missing = PureFactContext::new().assume_proposition(equal(view(985204, 985205), none()));
    assert_eq!(missing.reduce_by_decided_conditions(&proposition), None);
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}
