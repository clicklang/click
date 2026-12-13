//! The Integer conditional, `IntegerTerm::If`, mirrors the machine
//! `OldMachineTerm::If`: built without a decided condition or equal arms,
//! and reduced to one arm by a rewrite that decides its condition.

use super::*;
use crate::kernel::{CompareRelation, MachineIntegerType};

fn integer(id: u64) -> IntegerTerm {
    IntegerTerm::var(Variable(id))
}

fn is_zero(id: u64) -> crate::kernel::StoredConditionTerm {
    crate::kernel::StoredConditionTerm::from_written_machine_comparison(
        MachineIntegerType::Int32,
        CompareRelation::Equal,
        [
            crate::kernel::MachineOperandView::Old(&OldMachineTerm::var(Variable(id))),
            crate::kernel::MachineOperandView::Old(&OldMachineTerm::constant(0)),
        ],
    )
}

fn successor(id: u64) -> IntegerTerm {
    IntegerTerm::add(integer(id), IntegerTerm::constant_i64(1))
}

#[test]
fn retained_fold_literal_machine_guards_match_native_rewrites() {
    let _session = crate::kernel::VerificationSession::enter();
    let source = Variable(101_010);
    let replacement = IntegerTerm::constant_i64(42);
    let renamings = BTreeMap::new();
    for format in crate::kernel::machine_integer::FORMATS {
        let literal = |value| {
            Box::new(OldMachineTerm::machine_constant(
                MachineIntegerConstant::from_signed(format.format(), value).unwrap(),
            ))
        };
        let guards = [
            crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                format,
                CompareRelation::Equal,
                [
                    crate::kernel::MachineOperandView::Old(&literal(0).as_ref()),
                    crate::kernel::MachineOperandView::Old(&literal(0).as_ref()),
                ],
            ),
            crate::kernel::StoredConditionTerm::from_written_machine_comparison(
                format,
                CompareRelation::LessThan,
                [
                    crate::kernel::MachineOperandView::Old(&literal(1).as_ref()),
                    crate::kernel::MachineOperandView::Old(&literal(0).as_ref()),
                ],
            ),
            StoredConditionTerm::written_overflow(
                format,
                OverflowOperation::Add,
                [literal(1).as_ref(), literal(1).as_ref()].map(MachineOperandView::Old),
            ),
        ];
        for guard in guards {
            let native = IntegerTerm::If {
                condition: guard,
                then_term: IntegerTerm::Variable(source).into(),
                else_term: IntegerTerm::constant_i64(7).into(),
            };
            let mut import = KernelTermImport::default();
            let retained = import.integer(&native.clone().into());
            for substitute in [false, true] {
                let new_rewrite = || {
                    if substitute {
                        TermRewrite::for_integer_variables(source, &replacement, false, &renamings)
                    } else {
                        TermRewrite::empty()
                    }
                };
                let native = new_rewrite().integer(&native);
                let retained = new_rewrite().shared_fold_integer_child(&retained).unwrap();
                assert_eq!(
                    retained,
                    import.integer(&native.into()),
                    "format={format:?}"
                );
            }
        }
    }
}

#[test]
fn integer_conditional_is_built_only_when_undecided_with_distinct_arms() {
    assert_eq!(
        IntegerTerm::if_then_else_stored(
            crate::kernel::StoredConditionTerm::constant(true),
            integer(1),
            integer(2)
        ),
        integer(1)
    );
    assert_eq!(
        IntegerTerm::if_then_else_stored(
            crate::kernel::StoredConditionTerm::constant(false),
            integer(1),
            integer(2)
        ),
        integer(2)
    );
    assert_eq!(
        IntegerTerm::if_then_else_stored(is_zero(7), successor(1), successor(1)),
        successor(1)
    );
    let conditional = IntegerTerm::if_then_else_stored(is_zero(7), successor(1), integer(2));
    let IntegerTerm::If {
        then_term,
        else_term,
        ..
    } = &conditional
    else {
        panic!("an undecided conditional stands: {conditional}");
    };
    // The arms are shared nodes, so rebuilding the conditional reuses them.
    assert_eq!(*then_term, SharedIntegerTerm::from(successor(1)));
    assert_eq!(*else_term, SharedIntegerTerm::from(integer(2)));
    assert_eq!(
        SharedIntegerTerm::from(conditional.clone()),
        SharedIntegerTerm::from(IntegerTerm::if_then_else_stored(
            is_zero(7),
            successor(1),
            integer(2)
        ))
    );
    // Its condition is part of its identity.
    assert_ne!(
        conditional,
        IntegerTerm::if_then_else_stored(is_zero(8), successor(1), integer(2))
    );
}

#[test]
fn integer_conditional_is_one_arm_once_a_rewrite_decides_its_condition() {
    let conditional = IntegerTerm::if_then_else_stored(is_zero(7), successor(1), integer(2));
    let variable = OldMachineTerm::var(Variable(7));
    let (zero, one) = (OldMachineTerm::constant(0), OldMachineTerm::constant(1));
    let variable_root = crate::kernel::proof::term_rewrite::written_source_root(&variable);
    let zero_replacement = crate::kernel::proof::term_rewrite::written_replacement_root(&zero);
    assert_eq!(
        TermRewrite::for_bits(&variable_root, &zero_replacement).integer(&conditional),
        successor(1)
    );
    let variable_root = crate::kernel::proof::term_rewrite::written_source_root(&variable);
    let one_replacement = crate::kernel::proof::term_rewrite::written_replacement_root(&one);
    assert_eq!(
        TermRewrite::for_bits(&variable_root, &one_replacement).integer(&conditional),
        integer(2)
    );
    // A known condition decides it, as it decides a machine conditional.
    let known = ConditionFacts::default().with_inserted(is_zero(7), false);
    assert_eq!(
        TermRewrite::empty()
            .with_machine_citations(&known)
            .integer(&conditional),
        integer(2)
    );
    let unrelated = ConditionFacts::default().with_inserted(is_zero(8), true);
    assert_eq!(
        TermRewrite::empty()
            .with_machine_citations(&unrelated)
            .integer(&conditional),
        conditional
    );
}

#[test]
fn an_exact_integer_rewrite_that_makes_the_arms_equal_leaves_one_arm() {
    // `rewrite(x, y)` on `if c { x } else { y }` leaves `y`, as the
    // machine rewrite does, so `normalize` sees `y == y`.
    let conditional = IntegerTerm::if_then_else_stored(is_zero(7), integer(1), integer(2));
    let (from, to) = (
        SharedIntegerTerm::from(integer(1)),
        SharedIntegerTerm::from(integer(2)),
    );
    assert_eq!(
        TermRewrite::for_integer_exact(&from, &to).integer(&conditional),
        integer(2)
    );
    // Arms it leaves distinct keep the conditional's shape.
    let other = SharedIntegerTerm::from(integer(3));
    let IntegerTerm::If { else_term, .. } =
        TermRewrite::for_integer_exact(&from, &other).integer(&conditional)
    else {
        panic!("distinct arms keep the conditional");
    };
    assert_eq!(else_term, SharedIntegerTerm::from(integer(2)));
}

#[test]
fn integer_conditionals_are_alpha_equivalent_exactly_when_their_parts_are() {
    let left = SharedIntegerTerm::from(IntegerTerm::if_then_else_stored(
        is_zero(7),
        successor(1),
        integer(2),
    ));
    let same = SharedIntegerTerm::from(IntegerTerm::if_then_else_stored(
        is_zero(7),
        successor(1),
        integer(2),
    ));
    let swapped = SharedIntegerTerm::from(IntegerTerm::if_then_else_stored(
        is_zero(7),
        integer(2),
        successor(1),
    ));
    assert_eq!(
        crate::kernel::proof::fact_keys::integer_terms_alpha_equivalent(&left, &same),
        Some(true)
    );
    assert_eq!(
        crate::kernel::proof::fact_keys::integer_terms_alpha_equivalent(&left, &swapped),
        Some(false)
    );
}

#[cfg(test)]
mod scaling_tests {
    include!("../../../scaling_tests/kernel/proof/term_rewrite/integer_conditional_tests.rs");
}
