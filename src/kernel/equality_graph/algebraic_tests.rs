use super::*;
use crate::kernel::test_terms::{
    click_call, int32_literal, int32_var, root_condition, uint64_literal, uint64_var,
};
use std::sync::Arc;

pub(super) fn model_type(name: &str, field: AlgebraicValueType) -> AlgebraicType {
    let nominal = AlgebraicValueType::application(name.into(), vec![]);
    let variants: Arc<[AlgebraicVariantType]> = vec![
        AlgebraicVariantType {
            name: "Empty".into(),
            fields: vec![],
        },
        AlgebraicVariantType {
            name: "Node".into(),
            fields: vec![field],
        },
    ]
    .into();
    AlgebraicType::test_definition(nominal, variants)
}
pub(super) fn variable(ty: &AlgebraicType, id: u64) -> AlgebraicTerm {
    AlgebraicTerm {
        algebraic_type: ty.clone(),
        node: AlgebraicTermNode::Variable(Variable(id)),
    }
}
fn constructor(ty: &AlgebraicType, variant: &str, fields: Vec<AlgebraicValue>) -> AlgebraicTerm {
    AlgebraicTerm {
        algebraic_type: ty.clone(),
        node: AlgebraicTermNode::Constructor {
            variant: variant.into(),
            fields,
        },
    }
}
fn eq(a: &AlgebraicTerm, b: &AlgebraicTerm) -> Proposition {
    Proposition::Equal(
        Term::Algebraic(a.clone().into()),
        Term::Algebraic(b.clone().into()),
    )
}
fn condition(a: &AlgebraicTerm, b: &AlgebraicTerm, truth: bool) -> Proposition {
    Proposition::condition_is(
        crate::kernel::StoredConditionTerm::algebraic_equal(a, b),
        truth,
    )
}
fn scalar(id: u64) -> AlgebraicValue {
    AlgebraicValue::Program(crate::kernel::test_terms::int32_variable_value(id))
}

#[test]
fn algebraic_closure_connects_checked_aliases_in_both_orientations() {
    let ty = model_type("Model", AlgebraicValueType::Program(ProgramType::Int32));
    let (a, b, c) = (variable(&ty, 1), variable(&ty, 2), variable(&ty, 3));
    let empty = constructor(&ty, "Empty", vec![]);
    let node = constructor(&ty, "Node", vec![scalar(4)]);
    for ctor in [&empty, &node] {
        for reverse in [false, true] {
            let alias = if reverse { eq(&b, &a) } else { eq(&a, &b) };
            let context = PureFactContext::new()
                .assume_proposition(alias)
                .assume_proposition(condition(&c, &b, true))
                .assume_proposition(eq(&c, ctor));
            assert!(context.contains_known(&eq(&a, ctor)));
            assert!(context.contains_known(&condition(ctor, &a, true)));
            let mut derived = context.equality_graph.input_root();
            assert!(derived.append_inputs_from(&context.equality_graph));
            assert!(derived.are_algebraic_equal(&a, ctor));
        }
    }
}

#[test]
fn algebraic_closure_preserves_types_constructors_payloads_and_argument_order() {
    let ty = model_type("Model", AlgebraicValueType::Program(ProgramType::Int32));
    let same = model_type("Model", AlgebraicValueType::Program(ProgramType::Int32));
    let other = model_type("Other", AlgebraicValueType::Program(ProgramType::Int32));
    let changed = model_type("Model", AlgebraicValueType::Program(ProgramType::UInt32));
    let a = variable(&ty, 10);
    let node = constructor(&ty, "Node", vec![scalar(11)]);
    let mut graph = EqualityGraph::default();
    graph.add_algebraic_equality(&a, &node);
    assert!(graph.are_algebraic_equal(&variable(&same, 10), &node));
    assert!(!graph.are_algebraic_equal(&variable(&other, 10), &node));
    assert!(!graph.are_algebraic_equal(&variable(&changed, 10), &node));
    assert!(!graph.are_algebraic_equal(&a, &constructor(&ty, "Empty", vec![])));
    assert!(!graph.are_algebraic_equal(&a, &constructor(&ty, "Node", vec![scalar(12)])));
    assert!(!graph.add_algebraic_equality(&variable(&other, 10), &a));
    assert!(!graph.add_algebraic_equality(&a, &constructor(&ty, "Node", vec![])));
    let f = |name: &str, args: Vec<PureFunctionArgument>| AlgebraicTerm {
        algebraic_type: ty.clone(),
        node: AlgebraicTermNode::PureFunctionApplication {
            name: name.into(),
            arguments: args,
        },
    };
    let args = |x, y| {
        vec![
            PureFunctionArgument::algebraic(x),
            PureFunctionArgument::algebraic(y),
        ]
    };
    let b = variable(&ty, 13);
    assert!(!graph.are_algebraic_equal(
        &f("f", args(a.clone(), b.clone())),
        &f("f", args(b.clone(), a.clone()))
    ));
    assert!(!graph.are_algebraic_equal(
        &f("f", args(a.clone(), b.clone())),
        &f("g", args(a.clone(), b.clone()))
    ));
    graph.add_algebraic_equality(
        &f("f", args(a.clone(), b.clone())),
        &f("f", args(b.clone(), a.clone())),
    );
    assert!(!graph.are_algebraic_equal(&a, &b)); // no function injectivity
}

#[test]
fn algebraic_closure_propagates_late_model_and_scalar_merges_through_calls() {
    let ty = model_type("Model", AlgebraicValueType::Program(ProgramType::Int32));
    let (a, b) = (variable(&ty, 20), variable(&ty, 21));
    let call = |v| {
        click_call(
            "model_size",
            vec![PureFunctionArgument::algebraic(v)],
            crate::kernel::DeclaredResultType::int32(),
        )
    };
    let mut graph = EqualityGraph::default();
    assert!(!graph.are_int32_equal(&call(a.clone()), &call(b.clone())));
    graph.add_algebraic_equality(&a, &b);
    assert!(graph.are_int32_equal(&call(a), &call(b)));
    let lhs = constructor(&ty, "Node", vec![scalar(22)]);
    let rhs = constructor(&ty, "Node", vec![scalar(23)]);
    assert!(!graph.are_algebraic_equal(&lhs, &rhs));
    graph.add_int32_equality(&int32_var(Variable(22)), &int32_var(Variable(23)));
    assert!(graph.are_algebraic_equal(&lhs, &rhs));
}

#[test]
fn algebraic_closure_keeps_branch_scope() {
    let ty = model_type("Model", AlgebraicValueType::Program(ProgramType::Int32));
    let (a, b) = (variable(&ty, 30), variable(&ty, 31));
    let empty = constructor(&ty, "Empty", vec![]);
    let edge = eq(&a, &b);
    let ctor = eq(&b, &empty);
    let base = PureFactContext::new().assume_proposition(edge.clone());
    let branch = base.clone().assume_proposition(ctor.clone());
    assert!(!base.contains_known(&eq(&a, &empty)));
    assert!(branch.contains_known(&eq(&a, &empty)));
    assert!(
        !PureFactContext::new()
            .assume_proposition(ctor)
            .contains_known(&eq(&a, &empty))
    );
    assert!(
        !branch
            .restricted_to_facts(&[], std::slice::from_ref(&edge))
            .contains_known(&eq(&a, &empty))
    );
    let negative = base.assume_proposition(condition(&b, &empty, false));
    assert!(!negative.contains_known(&eq(&a, &empty)));
    assert!(negative.contains_known(&condition(&a, &empty, false)));
    assert!(!negative.contains_known(&condition(&a, &empty, true)));
}

#[test]
fn algebraic_closure_generic_arguments_and_constructor_field_order_remain_typed() {
    let pair = |argument| {
        AlgebraicType::single(
            "Pair".into(),
            vec![AlgebraicValueType::Program(argument)],
            vec![AlgebraicVariantType {
                name: "Node".into(),
                fields: vec![AlgebraicValueType::Program(ProgramType::Int32); 2],
            }]
            .into(),
        )
        .unwrap()
    };
    let ty = pair(ProgramType::Int32);
    let other = pair(ProgramType::UInt32);
    let mut graph = EqualityGraph::default();
    let a = constructor(&ty, "Node", vec![scalar(60), scalar(61)]);
    let b = constructor(&ty, "Node", vec![scalar(61), scalar(60)]);
    assert!(!graph.are_algebraic_equal(&a, &b));
    assert!(!graph.are_algebraic_equal(
        &a,
        &constructor(&other, "Node", vec![scalar(60), scalar(61)])
    ));
    graph.add_algebraic_equality(&variable(&ty, 62), &a);
    assert!(!graph.are_algebraic_equal(&variable(&other, 62), &a));
}

#[test]
fn algebraic_closure_pointer_payloads_require_full_value_equality() {
    let ty = model_type(
        "PointerModel",
        AlgebraicValueType::Program(ProgramType::Int32Pointer),
    );
    let pointer = |name: &str| Address::new(name.into(), AddressOffset::constant(0));
    let node = |p: Address| {
        constructor(
            &ty,
            "Node",
            vec![AlgebraicValue::Program(ProgramValue::Pointer(
                Pointer::new(p, ProgramType::Int32Pointer),
            ))],
        )
    };
    let mut graph = EqualityGraph::default();
    graph.add_equality(&pointer("a"), &pointer("b"));
    assert!(!graph.are_algebraic_equal(&node(pointer("a")), &node(pointer("b"))));
    graph.add_pointer_equality(
        &Pointer::new(pointer("a"), ProgramType::Int32Pointer),
        &Pointer::new(pointer("b"), ProgramType::Int32Pointer),
    );
    assert!(graph.are_algebraic_equal(&node(pointer("a")), &node(pointer("b"))));
}

#[test]
fn algebraic_closure_uses_the_resolved_type_across_independent_declarations() {
    let first = model_type("Model", AlgebraicValueType::Program(ProgramType::Int32));
    let second = model_type("Model", AlgebraicValueType::Program(ProgramType::Int32));
    let other = model_type("Model", AlgebraicValueType::Program(ProgramType::UInt32));
    assert!(Arc::ptr_eq(
        &first.shared_variants(),
        &second.shared_variants()
    ));
    let graph = EqualityGraph::default();
    assert!(graph.are_algebraic_equal(&variable(&first, 70), &variable(&second, 70)));
    drop(second);
    assert!(!graph.are_algebraic_equal(&variable(&first, 70), &variable(&other, 70)));
}

#[test]
fn scalar_conflicts_follow_model_congruence() {
    let _session = crate::kernel::VerificationSession::enter();
    let ty = model_type(
        "ConflictModel",
        AlgebraicValueType::Program(ProgramType::Int32),
    );
    let (a, b) = (variable(&ty, 900), variable(&ty, 901));
    let getter = |v| {
        click_call(
            "pending",
            vec![PureFunctionArgument::algebraic(v)],
            crate::kernel::DeclaredResultType::int32(),
        )
    };
    let value = |v, n| {
        Proposition::condition_is(
            root_condition::int32_equal(getter(v), int32_literal(n)),
            true,
        )
    };
    let first = value(a.clone(), 1);
    let second = value(b.clone(), 0);
    let edge = eq(&a, &b);
    let base = PureFactContext::new()
        .assume_proposition(first.clone())
        .assume_proposition(second);
    assert!(!base.equality_graph.has_scalar_constant_conflict());
    assert!(!base.is_inconsistent());
    let child = base.clone().assume_proposition(edge.clone());
    assert!(child.contains_known(&value(a.clone(), 0)));
    assert!(child.equality_graph.has_scalar_constant_conflict());
    assert!(child.is_inconsistent());
    assert!(child.contains_known(&Proposition::condition_is(
        crate::kernel::StoredConditionTerm::constant(false),
        true
    )));
    assert!(!base.equality_graph.has_scalar_constant_conflict());
    for weakened in [
        PureFactContext::new()
            .assume_proposition(first)
            .assume_proposition(edge.clone()),
        child.restricted_to_facts(&[], std::slice::from_ref(&edge)),
    ] {
        assert!(!weakened.equality_graph.has_scalar_constant_conflict());
        assert!(!weakened.is_inconsistent());
    }
}

#[test]
fn scalar_constant_conflicts_preserve_machine_widths() {
    let _session = crate::kernel::VerificationSession::enter();
    let mut graph = EqualityGraph::default();
    let (x, wide_x) = (int32_var(Variable(700)), uint64_var(Variable(700)));
    graph.add_int32_equality(&x, &int32_literal(0));
    graph.add_uint64_equality(&wide_x, &uint64_literal(1));
    assert!(!graph.has_scalar_constant_conflict());
    graph.add_uint64_equality(&wide_x, &uint64_literal(0));
    assert!(graph.has_scalar_constant_conflict());
    let mut graph = EqualityGraph::default();
    graph.add_int32_equality(&int32_literal(0), &int32_literal(1));
    assert!(graph.has_scalar_constant_conflict());
}

#[test]
fn scalar_read_conflicts_require_the_same_state() {
    let _session = crate::kernel::VerificationSession::enter();
    let p = Address::new("cell".into(), AddressOffset::constant(0));
    let before = SymbolicMemory::new().with_block("cell", 4).store(
        p.clone(),
        crate::kernel::test_terms::int32_variable_value(500),
    );
    let after = before.clone().store(
        p.clone(),
        crate::kernel::test_terms::int32_variable_value(501),
    );
    let memory = crate::kernel::intern_memory(before);
    let changed = crate::kernel::intern_memory(after);
    let read = |memory: crate::kernel::SharedMemory| {
        int32_var(crate::kernel::load_variable_for_cell_with_origin(
            &crate::kernel::ProgramPoint::starting_at(memory.memory()),
            &p,
            crate::kernel::LoadKind::Int32,
            4,
            &crate::kernel::ProgramPoint::starting_at(memory.memory()),
        ))
    };
    let value = |term, n| {
        Proposition::condition_is(root_condition::int32_equal(term, int32_literal(n)), true)
    };
    for (right_memory, conflict) in [(memory.clone(), true), (changed, false)] {
        let context = PureFactContext::new()
            .assume_proposition(value(read(memory.clone()), 0))
            .assume_proposition(value(read(right_memory), 1));
        assert_eq!(
            context.equality_graph.has_scalar_constant_conflict(),
            conflict
        );
        assert_eq!(context.is_inconsistent(), conflict);
    }
}

#[cfg(test)]
mod scaling_tests {
    include!("../../scaling_tests/kernel/equality_graph/algebraic_tests.rs");
}

#[test]
fn model_constructor_lookup_uses_shared_classes_and_scoped_evidence() {
    let ty = model_type(
        "ConstructorLookup",
        AlgebraicValueType::Program(ProgramType::Int32),
    );
    let (a, b, c) = (variable(&ty, 71), variable(&ty, 72), variable(&ty, 73));
    let ctor = constructor(&ty, "Node", vec![scalar(17)]);
    for reverse in [false, true] {
        let base = PureFactContext::new().assume_proposition(eq(&a, &b));
        let joined = if reverse {
            base.clone()
                .assume_proposition(eq(&c, &ctor))
                .assume_proposition(eq(&b, &c))
        } else {
            base.clone()
                .assume_proposition(eq(&b, &c))
                .assume_proposition(eq(&c, &ctor))
        };
        assert_eq!(joined.known_algebraic_constructor(&a), Some(ctor.clone()));
        assert_eq!(base.known_algebraic_constructor(&a), None);
        let unjoined = base.clone().assume_proposition(eq(&c, &ctor));
        assert_eq!(unjoined.known_algebraic_constructor(&a), None);
        assert_eq!(unjoined.known_algebraic_constructor(&c), Some(ctor.clone()));
        assert_eq!(joined.known_algebraic_constructor(&a), Some(ctor.clone()));
    }
    let other_ty = model_type(
        "OtherConstructorLookup",
        AlgebraicValueType::Program(ProgramType::Int32),
    );
    let other = variable(&other_ty, 71);
    let joined = PureFactContext::new().assume_proposition(eq(&a, &ctor));
    assert_eq!(joined.known_algebraic_constructor(&other), None);
}

#[test]
fn model_constructor_lookup_prefers_a_stated_constructor_on_an_infeasible_path() {
    // `__rb_insert` matches `c.model` as `Left` on a path where `c.model` is
    // also derived to be `Top`. The class keeps one witness, so the stated
    // constructor must win whichever reached the class first.
    let ty = model_type(
        "StatedConstructor",
        AlgebraicValueType::Program(ProgramType::Int32),
    );
    let (model, alias) = (variable(&ty, 81), variable(&ty, 82));
    let empty = constructor(&ty, "Empty", vec![]);
    let node = constructor(&ty, "Node", vec![scalar(18)]);
    for derived_first in [false, true] {
        let base = PureFactContext::new().assume_proposition(eq(&model, &alias));
        let joined = if derived_first {
            base.assume_proposition(eq(&alias, &empty))
                .assume_proposition(eq(&model, &node))
        } else {
            base.assume_proposition(eq(&model, &node))
                .assume_proposition(eq(&alias, &empty))
        };
        assert_eq!(
            joined.known_algebraic_constructor(&model),
            Some(node.clone())
        );
        assert_eq!(
            joined.known_algebraic_constructor(&alias),
            Some(empty.clone())
        );
    }
}

#[test]
fn constructor_classes_join_fields_and_refute_distinct_variants() {
    let _session = crate::kernel::VerificationSession::enter();
    let ty = model_type("Injective", AlgebraicValueType::Program(ProgramType::Int32));
    let (model, alias) = (variable(&ty, 90), variable(&ty, 91));
    let first = eq(&model, &constructor(&ty, "Node", vec![scalar(92)]));
    let second = eq(&constructor(&ty, "Node", vec![scalar(93)]), &alias);
    let fields = Proposition::condition_is(
        root_condition::int32_equal(int32_var(Variable(92)), int32_var(Variable(93))),
        true,
    );
    let edge = eq(&model, &alias);
    let base = PureFactContext::new()
        .assume_proposition(first.clone())
        .assume_proposition(second.clone());
    assert!(!base.contains_known(&fields));
    let joined = base.clone().assume_proposition(edge.clone());
    assert!(joined.contains_known(&fields));
    assert!(!joined.equality_graph.has_scalar_constant_conflict());
    assert!(!base.contains_known(&fields));
    for weakened in [
        PureFactContext::new()
            .assume_proposition(second)
            .assume_proposition(edge.clone()),
        joined.restricted_to_facts(&[], &[first.clone(), edge.clone()]),
    ] {
        assert!(!weakened.contains_known(&fields));
    }

    let empty = eq(&alias, &constructor(&ty, "Empty", vec![]));
    let held = PureFactContext::new().assume_proposition(first);
    let refuted = held
        .clone()
        .assume_proposition(empty.clone())
        .assume_proposition(edge.clone());
    assert!(refuted.equality_graph.has_scalar_constant_conflict());
    assert!(refuted.is_inconsistent());
    for weakened in [
        held.clone().assume_proposition(empty),
        held.assume_proposition(edge),
    ] {
        assert!(!weakened.equality_graph.has_scalar_constant_conflict());
    }
}

/// A field holding a value of an abstract type is that value's term: two
/// constructors whose abstract payloads are equal are equal, and unequal
/// payloads keep them apart.
#[test]
fn algebraic_closure_abstract_payloads_follow_their_terms() {
    let parameter = AlgebraicType::parameter("T".into());
    let ty = model_type(
        "Maybe",
        AlgebraicValueType::Program(ProgramType::Parameter(TypeParameterName::of(&parameter))),
    );
    let payload =
        |id| AlgebraicValue::Program(ProgramValue::Parameter(Box::new(variable(&parameter, id))));
    let some = |id| constructor(&ty, "Node", vec![payload(id)]);
    let mut graph = EqualityGraph::default();
    assert!(!graph.are_algebraic_equal(&some(70), &some(71)));
    graph.add_algebraic_equality(&variable(&parameter, 70), &variable(&parameter, 71));
    assert!(graph.are_algebraic_equal(&some(70), &some(71)));
    assert!(!graph.are_algebraic_equal(&some(70), &some(72)));
}

/// Constructor injectivity on a pointer field gives the pointers' equality
/// component by component: `Node(p) == Node(q)` makes `p` and `q` the same
/// address with the same provenance, as a stated pointer equality does.
#[test]
fn constructor_injectivity_splits_pointer_fields() {
    let _session = crate::kernel::VerificationSession::enter();
    let ty = model_type(
        "PointerInjective",
        AlgebraicValueType::Program(ProgramType::Int32Pointer),
    );
    let (p, q) = (
        Address::symbolic(Variable(94)),
        Address::symbolic(Variable(95)),
    );
    let node = |address: &Address| {
        constructor(
            &ty,
            "Node",
            vec![AlgebraicValue::Program(ProgramValue::Pointer(
                Pointer::new(address.clone(), ProgramType::Int32Pointer),
            ))],
        )
    };
    let (model, alias) = (variable(&ty, 96), variable(&ty, 97));
    let base = PureFactContext::new()
        .assume_proposition(eq(&model, &node(&p)))
        .assume_proposition(eq(&node(&q), &alias));
    assert!(!base.equality_graph.are_equal(&p, &q));
    assert!(!base.equality_graph.provenance_equal(&p, &q));
    let joined = base.assume_proposition(eq(&model, &alias));
    assert!(
        joined
            .equality_graph
            .are_algebraic_equal(&node(&p), &node(&q))
    );
    assert!(joined.equality_graph.are_equal(&p, &q));
    assert!(joined.equality_graph.provenance_equal(&p, &q));
}

/// A full value is injective in its components, including the metadata
/// carried by a slice. A read producing it is never injective in its cell.
#[test]
fn complete_pointer_projections_share_one_rule_without_identifying_the_cells() {
    use super::wide_pointer_tests::{complete_equal, count};
    let _session = crate::kernel::VerificationSession::enter();
    let ty = model_type(
        "WrappedRead",
        AlgebraicValueType::Program(ProgramType::SlicePointer(
            crate::kernel::SliceElement::UInt8,
        )),
    );
    let wrap = |value: &Pointer| {
        constructor(
            &ty,
            "Node",
            vec![AlgebraicValue::Program(ProgramValue::Pointer(
                value.clone(),
            ))],
        )
    };
    let point = crate::kernel::ProgramPoint::starting_at(&crate::kernel::SymbolicMemory::new())
        .for_exact_read();
    let [x, y] = [832_010, 832_011].map(|i| Address::symbolic(Variable(i)));
    let read = |cell: &Address, n| {
        Pointer::from_point_read(point.clone(), ProgramType::UInt8Pointer, cell)
            .with_element_count_variable(Variable(n))
    };
    let a = read(&x, 832_012);
    let b = read(&y, 832_013);
    for by_field in [false, true] {
        for early in [false, true] {
            let mut graph = EqualityGraph::default();
            let check = |graph: &EqualityGraph, expected| {
                assert_eq!(
                    graph.knows_condition(&complete_equal(&a, &b), true),
                    expected
                );
                assert_eq!(
                    graph.provenance_equal(a.provenance(), b.provenance()),
                    expected
                );
                assert_eq!(
                    graph.bounds_owners_equal(a.bounds_owner().unwrap(), b.bounds_owner().unwrap()),
                    expected
                );
                assert_eq!(
                    graph.are_uint64_equal(&count(832_012), &count(832_013)),
                    expected
                );
                assert!(!graph.are_equal(&x, &y));
            };
            if !early {
                check(&graph, false);
            }
            let mut sibling = graph.clone();
            if by_field {
                graph.add_algebraic_equality(&wrap(&a), &wrap(&b));
            } else {
                graph.add_pointer_equality(&a, &b);
            }
            check(&graph, true);
            assert!(graph.are_equal(a.address(), b.address()));
            sibling.add_equality(a.address(), b.address());
            check(&sibling, false);
        }
    }
}

/// The element count of a wide pointer field joins the same rule:
/// `Some(s) == Some(t)` gives `s.len() == t.len()` (`design/rust-slice-values.md`).
#[test]
fn constructor_injectivity_splits_wide_pointer_counts() {
    let _session = crate::kernel::VerificationSession::enter();
    // The field is a `[u8]` slice: a wide pointer has its slice pointer
    // type, which a thin `uint8*` field does not accept.
    let ty = model_type(
        "WidePointerInjective",
        AlgebraicValueType::Program(ProgramType::SlicePointer(
            crate::kernel::SliceElement::UInt8,
        )),
    );
    let (p, q) = (
        Address::symbolic(Variable(98)),
        Address::symbolic(Variable(99)),
    );
    let (n, m) = (uint64_var(Variable(100)), uint64_var(Variable(101)));
    let node = |address: &Address, count: &KernelTerm| {
        let crate::kernel::KernelTermNode::Variable(count) = count.node() else {
            panic!("a count variable");
        };
        constructor(
            &ty,
            "Node",
            vec![AlgebraicValue::Program(ProgramValue::Pointer(
                Pointer::new(address.clone(), ProgramType::UInt8Pointer)
                    .with_element_count_variable(*count),
            ))],
        )
    };
    let (model, alias) = (variable(&ty, 102), variable(&ty, 103));
    let base = PureFactContext::new()
        .assume_proposition(eq(&model, &node(&p, &n)))
        .assume_proposition(eq(&node(&q, &m), &alias));
    assert!(!base.equality_graph.are_uint64_equal(&n, &m));
    let joined = base.assume_proposition(eq(&model, &alias));
    assert!(
        joined
            .equality_graph
            .are_algebraic_equal(&node(&p, &n), &node(&q, &m))
    );
    assert!(joined.equality_graph.are_uint64_equal(&n, &m));
    assert!(joined.equality_graph.are_equal(&p, &q));
}

#[test]
fn an_algebraic_equality_condition_is_stated_as_its_equation() {
    // A Rust `matches!(s, Shape::Empty)` condition is the native
    // `AlgebraicEqual(s, Empty)`; the written `s == Shape::Empty` lowers to
    // `Equal(s, Empty)`. `condition_is` states the condition as that
    // equation, so the two are one fact and the condition raises to a
    // comparison that lowers back to it, at either polarity.
    let ty = model_type("Shape", AlgebraicValueType::Program(ProgramType::Int32));
    let s = variable(&ty, 1);
    let empty = constructor(&ty, "Empty", vec![]);
    assert_eq!(condition(&s, &empty, true), eq(&s, &empty));
    assert_eq!(
        condition(&s, &empty, false),
        Proposition::Not(Box::new(eq(&s, &empty)))
    );
    let negated = PureFactContext::new().assume_proposition(condition(&s, &empty, false));
    assert!(negated.contains_known(&Proposition::Not(Box::new(eq(&empty, &s)))));
}
