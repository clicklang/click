//! A match whose scrutinee's class holds a constructor joins its taken arm
//! (`terms/constructor_matches.rs`).
use super::algebraic_tests::{model_type, variable};
use super::*;

pub(super) fn integer_model() -> AlgebraicType {
    model_type("Packet", AlgebraicValueType::Integer)
}

pub(super) fn node(ty: &AlgebraicType, field: IntegerTerm) -> AlgebraicTerm {
    AlgebraicTerm {
        algebraic_type: ty.clone(),
        node: AlgebraicTermNode::Constructor {
            variant: "Node".into(),
            fields: vec![AlgebraicValue::Integer(field)],
        },
    }
}

pub(super) fn empty(ty: &AlgebraicType) -> AlgebraicTerm {
    AlgebraicTerm {
        algebraic_type: ty.clone(),
        node: AlgebraicTermNode::Constructor {
            variant: "Empty".into(),
            fields: vec![],
        },
    }
}

/// `match scrutinee { Empty => empty_value, Node(binder) => binder + offset }`.
pub(super) fn integer_match(
    scrutinee: AlgebraicTerm,
    binder: u64,
    empty_value: i64,
    offset: i64,
) -> IntegerTerm {
    let bound = IntegerTerm::Variable(Variable(binder));
    IntegerTerm::AlgebraicMatch {
        scrutinee: Box::new(scrutinee),
        arms: vec![
            AlgebraicIntegerMatchArm {
                binding_names: Default::default(),
                variant: "Empty".into(),
                bindings: vec![],
                body: IntegerTerm::constant_i64(empty_value).into(),
            },
            AlgebraicIntegerMatchArm {
                binding_names: Default::default(),
                variant: "Node".into(),
                bindings: vec![AlgebraicValue::Integer(bound.clone())],
                body: IntegerTerm::Add(bound.into(), IntegerTerm::constant_i64(offset).into())
                    .into(),
            },
        ],
    }
}

pub(super) fn plus(term: IntegerTerm, offset: i64) -> IntegerTerm {
    IntegerTerm::Add(term.into(), IntegerTerm::constant_i64(offset).into())
}

#[test]
fn a_match_on_a_written_constructor_equals_its_taken_arm() {
    let ty = integer_model();
    let x = IntegerTerm::Variable(Variable(990_001));
    let graph = EqualityGraph::default();
    let matched = integer_match(node(&ty, x.clone()), 990_002, 0, 1);
    assert!(graph.are_integer_equal(&matched, &plus(x.clone(), 1)));
    assert!(!graph.are_integer_equal(&matched, &plus(x, 2)));
    let matched = integer_match(empty(&ty), 990_003, 5, 1);
    assert!(graph.are_integer_equal(&matched, &IntegerTerm::constant_i64(5)));
}

#[test]
fn a_match_joins_its_arm_when_its_scrutinee_learns_a_constructor() {
    let ty = integer_model();
    let s = variable(&ty, 990_011);
    let x = IntegerTerm::Variable(Variable(990_012));
    let matched = integer_match(s.clone(), 990_013, 0, 1);
    let mut graph = EqualityGraph::default();
    assert!(!graph.are_integer_equal(&matched, &plus(x.clone(), 1)));
    graph.add_algebraic_equality(&s, &node(&ty, x.clone()));
    assert!(graph.are_integer_equal(&matched, &plus(x, 1)));
}

#[test]
fn a_match_interned_after_its_scrutinee_learned_a_constructor_joins_its_arm() {
    let ty = integer_model();
    let s = variable(&ty, 990_021);
    let mut graph = EqualityGraph::default();
    graph.add_algebraic_equality(&s, &empty(&ty));
    let matched = integer_match(s, 990_022, 7, 1);
    assert!(graph.are_integer_equal(&matched, &IntegerTerm::constant_i64(7)));
}

#[test]
fn a_match_on_an_unknown_scrutinee_joins_nothing() {
    let ty = integer_model();
    let s = variable(&ty, 990_031);
    let t = variable(&ty, 990_032);
    let x = IntegerTerm::Variable(Variable(990_033));
    let matched = integer_match(s.clone(), 990_034, 0, 0);
    let mut graph = EqualityGraph::default();
    graph.add_algebraic_equality(&s, &t);
    assert!(!graph.are_integer_equal(&matched, &x));
    assert!(!graph.are_integer_equal(&matched, &IntegerTerm::constant_i64(0)));
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/equality_graph/constructor_match_tests.rs");
}
