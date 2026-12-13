use super::*;
use crate::kernel::{CompareRelation, MachineIntegerType};
use std::cell::Cell;

fn fact(variable: u64, value: i64) -> Proposition {
    Proposition::condition_is(
        crate::kernel::StoredConditionTerm::from_written_machine_comparison(
            MachineIntegerType::Int32,
            CompareRelation::Equal,
            [
                crate::kernel::MachineOperandView::Old(&OldMachineTerm::var(Variable(variable))),
                crate::kernel::MachineOperandView::Old(&OldMachineTerm::constant(value as _)),
            ],
        ),
        true,
    )
}

fn exit(restated: Vec<Proposition>) -> LoopExitFacts {
    LoopExitFacts {
        stated: Vec::new().into(),
        disjunct: Vec::new(),
        restated,
        successor_equations: Vec::new(),
        obligations: Vec::new(),
        borrow_evidence: crate::kernel::borrows::empty_checked_borrow_evidence_sequence(),
    }
}

fn kept(exits: &[LoopExitFacts]) -> Vec<Proposition> {
    facts_every_exit_restates(exits, &[])
        .into_iter()
        .map(|fact| fact.proposition().clone())
        .collect()
}

#[test]
fn merged_exit_equations_are_private_to_otherwise() {
    let fresh = crate::kernel::test_terms::int32_variable_value(100);
    let make = |value: u32, guard: i64| {
        let mut restatement = LoopExitRestatement::default();
        restatement.pin(
            &fresh,
            &crate::kernel::test_terms::int32_literal_value(value),
        );
        restatement.restate(
            vec![ExecutionPureFact::new(fact(1, guard))].into(),
            Vec::new(),
            crate::kernel::borrows::empty_checked_borrow_evidence_sequence(),
            false,
        )
    };
    let expected = Proposition::Or(Box::new(fact(100, 7)), Box::new(fact(100, 9)));
    let (facts, _, _) =
        join_loop_exit_paths(vec![make(7, 0), make(9, 1)], LoopExitFactsMode::Common).unwrap();
    assert!(!facts.iter().any(|fact| fact.proposition() == &expected));
    assert!(
        !facts
            .iter()
            .any(|entry| entry.proposition() == &fact(100, 7))
    );
    assert!(
        !facts
            .iter()
            .any(|entry| entry.proposition() == &fact(100, 9))
    );
    let (guard_proof_facts, _, _) =
        join_loop_exit_paths(vec![make(7, 0), make(9, 1)], LoopExitFactsMode::Otherwise).unwrap();
    assert!(
        guard_proof_facts
            .iter()
            .any(|entry| { entry.proposition() == &expected && !entry.is_public() })
    );
    // An exit with no equation cannot be silently omitted from the join.
    let unknown = LoopExitFacts::unabstracted(
        vec![ExecutionPureFact::new(fact(1, 2))].into(),
        Vec::new(),
        crate::kernel::borrows::empty_checked_borrow_evidence_sequence(),
    );
    let (facts, _, _) =
        join_loop_exit_paths(vec![make(7, 0), unknown], LoopExitFactsMode::Common).unwrap();
    assert!(!facts.iter().any(|entry| entry.proposition() == &expected));
    assert!(
        !facts
            .iter()
            .any(|entry| entry.proposition() == &fact(100, 7))
    );
}

#[test]
fn scoped_join_matches_a_stated_fact_with_a_restatement() {
    let mut first = exit(vec![fact(10, 7)]);
    first.stated = vec![ExecutionPureFact::new(fact(1, 7))].into();
    let mut second = exit(vec![fact(20, 7)]);
    second.stated = vec![ExecutionPureFact::new(fact(10, 7))].into();
    let (facts, _, _) =
        join_loop_exit_paths(vec![first, second], LoopExitFactsMode::Common).unwrap();
    assert_eq!(
        facts
            .iter()
            .map(ExecutionPureFact::proposition)
            .collect::<Vec<_>>(),
        vec![&fact(10, 7)]
    );
}

#[test]
fn scoped_join_ignores_the_names_of_quantified_witnesses() {
    let quantified = |name: &str, variable: u64| {
        crate::kernel::quantifiers::test_exists(
            name.to_owned(),
            Variable(variable),
            Sort::ProgramInt32,
            fact(variable, 7),
        )
    };
    let first = quantified("first", 10);
    let second = quantified("second", 20);
    let (facts, _, _) = join_loop_exit_paths(
        vec![exit(vec![first.clone()]), exit(vec![second])],
        LoopExitFactsMode::Common,
    )
    .unwrap();
    assert_eq!(
        facts
            .iter()
            .map(ExecutionPureFact::proposition)
            .collect::<Vec<_>>(),
        vec![&first]
    );
}

/// A fact is kept only when every exit restates that very proposition.
#[test]
fn only_a_fact_every_exit_restates_is_kept() {
    let merged = 7_000_001;
    // Every exit restates it: kept once, in the first exit's order.
    assert_eq!(
        kept(&[
            exit(vec![fact(merged, 1), fact(merged, 2), fact(merged, 1)]),
            exit(vec![fact(merged, 2), fact(merged, 1)]),
            exit(vec![fact(merged, 1), fact(merged, 2), fact(merged, 3)]),
        ]),
        vec![fact(merged, 1), fact(merged, 2)],
    );
    // All but one exit restate it.
    assert!(
        kept(&[
            exit(vec![fact(merged, 1)]),
            exit(vec![fact(merged, 1)]),
            exit(vec![fact(merged, 2)]),
        ])
        .is_empty()
    );
    // An exit that restates nothing keeps nothing, whichever it is.
    assert!(kept(&[exit(vec![fact(merged, 1)]), exit(Vec::new())]).is_empty());
    assert!(kept(&[exit(Vec::new()), exit(vec![fact(merged, 1)])]).is_empty());
    // The same words about different symbols are different facts: each
    // exit's own name for something (an arm binding, say) is not shared.
    assert!(
        kept(&[
            exit(vec![fact(7_000_010, 1)]),
            exit(vec![fact(7_000_011, 1)]),
        ])
        .is_empty()
    );
    // A fact the exits already share as stated is not added again.
    let shared = [ExecutionPureFact::new(fact(merged, 1))];
    assert!(
        facts_every_exit_restates(
            &[exit(vec![fact(merged, 1)]), exit(vec![fact(merged, 1)])],
            &shared,
        )
        .is_empty()
    );
}

/// The intersection is one indexing pass per exit and one lookup pass
/// over the first exit's facts: its comparisons grow with the exits
/// times the facts times a logarithm, along either axis, and never with
/// the square of either.
#[test]
fn facts_in_every_exit_cost_exits_times_facts() {
    #[derive(Eq)]
    struct Counted<'a>(usize, &'a Cell<usize>);
    impl PartialEq for Counted<'_> {
        fn eq(&self, other: &Self) -> bool {
            self.cmp(other).is_eq()
        }
    }
    impl PartialOrd for Counted<'_> {
        fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
            Some(self.cmp(other))
        }
    }
    impl Ord for Counted<'_> {
        fn cmp(&self, other: &Self) -> std::cmp::Ordering {
            self.1.set(self.1.get() + 1);
            self.0.cmp(&other.0)
        }
    }
    for (exits, facts) in [
        (4usize, 64usize),
        (16, 64),
        (64, 64),
        (256, 64),
        (8, 16),
        (8, 64),
        (8, 256),
        (8, 1024),
    ] {
        let comparisons = Cell::new(0);
        let sets = (0..exits)
            .map(|_| {
                (0..facts)
                    .rev()
                    .map(|fact| Counted(fact, &comparisons))
                    .collect::<Vec<_>>()
            })
            .collect::<Vec<_>>();
        let positions =
            positions_in_every_set(sets[0].iter(), sets[1..].iter().map(|set| set.iter()));
        assert_eq!(positions.len(), facts);
        assert!(
            comparisons.get() <= 4 * exits * facts * (facts.ilog2() as usize + 1),
            "{exits} exits of {facts} facts: {} comparisons",
            comparisons.get()
        );
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/loops/loop_exit_shared_fact_tests.rs");
}

#[test]
fn algebraic_exit_pins_drop_private_aliases_but_keep_constructors() {
    let variants: std::sync::Arc<[crate::kernel::AlgebraicVariantType]> =
        vec![crate::kernel::AlgebraicVariantType {
            name: "Done".into(),
            fields: Vec::new(),
        }]
        .into();
    let value_type = crate::kernel::AlgebraicValueType::Algebraic {
        name: "Model".into(),
        arguments: Vec::new(),
    };
    let ty = AlgebraicType {
        rigid: false,
        name: "Model".into(),
        arguments: Vec::new(),
        variants: variants.clone(),
        schemas: std::sync::Arc::new(crate::kernel::AlgebraicSchemas::new(BTreeMap::from([(
            value_type, variants,
        )]))),
    };
    let symbol = |id| {
        AlgebraicValue::Algebraic(AlgebraicTerm {
            algebraic_type: ty.clone(),
            node: AlgebraicTermNode::Variable(Variable(id)),
        })
    };
    let fresh = symbol(100);
    let held = symbol(101);
    let mut aliases = LoopExitRestatement::default();
    aliases.pin_resource_value(&fresh, &held);
    let alias_exit = aliases.restate(
        Vec::new().into(),
        Vec::new(),
        crate::kernel::borrows::empty_checked_borrow_evidence_sequence(),
        false,
    );
    assert!(alias_exit.successor_equations.is_empty());
    assert!(alias_exit.disjunct.is_empty());

    // Two successor fields that held the same private symbol retain their
    // equality through the first successor name, rather than losing aliasing.
    let other_fresh = symbol(102);
    let mut shared = LoopExitRestatement::default();
    shared.pin_resource_value(&fresh, &held);
    shared.pin_resource_value(&other_fresh, &held);
    let expected_shared = Proposition::Equal(
        resource_value_term(&other_fresh),
        resource_value_term(&fresh),
    );
    let shared_exit = shared.restate(
        Vec::new().into(),
        Vec::new(),
        crate::kernel::borrows::empty_checked_borrow_evidence_sequence(),
        false,
    );
    assert_eq!(shared_exit.successor_equations, vec![expected_shared]);

    // Constructor pins describe the successor's actual value; unlike a
    // private symbolic alias, they must survive the join.
    let constructor = AlgebraicValue::Algebraic(AlgebraicTerm {
        algebraic_type: ty,
        node: AlgebraicTermNode::Constructor {
            variant: "Done".into(),
            fields: Vec::new(),
        },
    });
    let mut concrete = LoopExitRestatement::default();
    concrete.pin_resource_value(&fresh, &constructor);
    let expected = concrete.equations.clone();
    let concrete_exit = concrete.restate(
        Vec::new().into(),
        Vec::new(),
        crate::kernel::borrows::empty_checked_borrow_evidence_sequence(),
        false,
    );
    assert_eq!(concrete_exit.successor_equations, expected);
    assert_eq!(concrete_exit.disjunct, expected);
}
