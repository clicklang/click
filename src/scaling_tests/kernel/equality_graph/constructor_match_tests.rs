// Scaling tests of `src/kernel/equality_graph/constructor_match_tests.rs`:
// deterministic work measured at several input sizes. Included into its
// `scaling_tests` module; see "Scaling tests" in `docs/internals/testing.md`.

use super::*;

const SIZES: [usize; 3] = [8, 64, 512];

fn assert_constant(label: &str, costs: &[usize]) {
    assert!(
        costs.windows(2).all(|pair| pair[0] == pair[1]),
        "{label}: work grew with unrelated input: {costs:?}"
    );
}

/// Each size is 8 times the last; linear work grows by at most 10 times.
fn assert_linear(label: &str, costs: &[usize]) {
    assert!(
        costs.windows(2).all(|pair| pair[1] <= 10 * pair[0]),
        "{label}: superlinear work: {costs:?}"
    );
}

#[test]
fn a_constructor_reaching_one_class_ignores_matches_waiting_on_others() {
    let ty = integer_model();
    let costs = SIZES.map(|count| {
        let _session = crate::kernel::VerificationSession::enter();
        let mut graph = EqualityGraph::default();
        for i in 0..count as u64 {
            let other = integer_match(variable(&ty, 991_000 + i), 992_000 + i, 0, 1);
            graph.are_integer_equal(&other, &IntegerTerm::constant_i64(0));
        }
        let s = variable(&ty, 990_101);
        let x = IntegerTerm::Variable(Variable(990_102));
        let matched = integer_match(s.clone(), 990_103, 0, 1);
        graph.are_integer_equal(&matched, &IntegerTerm::constant_i64(0));
        let (joined, work) = crate::instrumentation::measure_deterministic_work(|| {
            graph.add_algebraic_equality(&s, &node(&ty, x.clone()));
            graph.are_integer_equal(&matched, &plus(x.clone(), 1))
        });
        assert!(joined);
        work
    });
    assert_constant("unrelated waiting matches", &costs);
}

#[test]
fn matches_waiting_on_one_scrutinee_fire_in_linear_work() {
    let ty = integer_model();
    let costs = SIZES.map(|count| {
        let _session = crate::kernel::VerificationSession::enter();
        let mut graph = EqualityGraph::default();
        let s = variable(&ty, 990_201);
        let x = IntegerTerm::Variable(Variable(990_202));
        let matches = (0..count as i64)
            .map(|i| integer_match(s.clone(), 993_000 + i as u64, 0, i))
            .collect::<Vec<_>>();
        for matched in &matches {
            graph.are_integer_equal(matched, &IntegerTerm::constant_i64(0));
        }
        let ((), work) = crate::instrumentation::measure_deterministic_work(|| {
            graph.add_algebraic_equality(&s, &node(&ty, x.clone()));
        });
        let last = count as i64 - 1;
        assert!(graph.are_integer_equal(&matches[last as usize], &plus(x.clone(), last)));
        work
    });
    assert_linear("matches on one scrutinee", &costs);
}

#[test]
fn a_chain_of_matches_does_linear_work_beyond_the_arm_selection() {
    let nominal = AlgebraicValueType::Algebraic {
        name: "Chain".into(),
        arguments: vec![],
    };
    let ty = model_type("Chain", nominal);
    // `Node(t) => match t { .. }` to the given depth, over a nested value.
    let chain_match = |depth: usize| {
        let mut body: IntegerTerm = IntegerTerm::constant_i64(1);
        let mut binders = Vec::new();
        for level in (0..depth).rev() {
            let binder = variable(&ty, 994_000 + level as u64);
            binders.push(binder.clone());
            let scrutinee = if level == 0 {
                variable(&ty, 990_301)
            } else {
                variable(&ty, 994_000 + level as u64 - 1)
            };
            body = IntegerTerm::AlgebraicMatch {
                scrutinee: Box::new(scrutinee),
                arms: vec![
                    AlgebraicIntegerMatchArm {
                        binding_names: Default::default(),
                        variant: "Empty".into(),
                        bindings: vec![],
                        body: IntegerTerm::constant_i64(0).into(),
                    },
                    AlgebraicIntegerMatchArm {
                        binding_names: Default::default(),
                        variant: "Node".into(),
                        bindings: vec![AlgebraicValue::Algebraic(binder)],
                        body: body.into(),
                    },
                ],
            };
        }
        body
    };
    let value_of_depth = |depth: usize| {
        let mut value = AlgebraicTerm {
            algebraic_type: ty.clone(),
            node: AlgebraicTermNode::Constructor {
                variant: "Empty".into(),
                fields: vec![],
            },
        };
        for _ in 0..depth {
            value = AlgebraicTerm {
                algebraic_type: ty.clone(),
                node: AlgebraicTermNode::Constructor {
                    variant: "Node".into(),
                    fields: vec![AlgebraicValue::Algebraic(value)],
                },
            };
        }
        value
    };
    let depths = [4, 16, 64];
    let extra = depths.map(|depth| {
        let _session = crate::kernel::VerificationSession::enter();
        let value = value_of_depth(depth);
        let matched = chain_match(depth);
        let s = variable(&ty, 990_301);
        let mut graph = EqualityGraph::default();
        let (joined, work) = crate::instrumentation::measure_deterministic_work(|| {
            graph.add_algebraic_equality(&s, &value);
            graph.are_integer_equal(&matched, &IntegerTerm::constant_i64(1))
        });
        assert!(joined, "depth {depth}");
        let selection = lowering_selection_work(&matched, &value);
        assert!(selection < work, "depth {depth}: {selection} vs {work}");
        work - selection
    });
    // Selecting through nested matches substitutes each field into the
    // remaining body, so the selection itself is quadratic in depth; lowering
    // paid it on every lowering before the rule. Beyond it, the rule's own
    // work is linear: each depth is 4 times the last.
    assert!(
        extra.windows(2).all(|pair| pair[1] <= 5 * pair[0]),
        "match chain: work beyond the selection is superlinear: {extra:?}"
    );
}

/// The work of the arm selection lowering performed before the rule,
/// `TermRewrite::reduce_constructor_match`, on the same match and value.
fn lowering_selection_work(matched: &IntegerTerm, value: &AlgebraicTerm) -> usize {
    use crate::kernel::{KernelTermImport, KernelTermNode};
    let term = KernelTermImport::default().integer(&matched.clone().into());
    let KernelTermNode::Match(selected) = term.node() else {
        panic!("a match");
    };
    let mut selected = selected.clone();
    selected.arguments[0] = KernelTermImport::default().algebraic(value);
    let (arm, work) = crate::instrumentation::measure_deterministic_work(|| {
        crate::kernel::proof::term_rewrite::TermRewrite::reduce_constructor_match(&selected)
    });
    assert!(arm.is_some());
    work
}

#[test]
fn a_written_constructor_match_ignores_an_unrelated_graph() {
    let ty = integer_model();
    let costs = SIZES.map(|count| {
        let _session = crate::kernel::VerificationSession::enter();
        let mut graph = EqualityGraph::default();
        for i in 0..count as u64 {
            graph.add_integer_equality(
                &IntegerTerm::Variable(Variable(995_000 + 2 * i)).into(),
                &IntegerTerm::Variable(Variable(995_001 + 2 * i)).into(),
            );
        }
        let x = IntegerTerm::Variable(Variable(990_401));
        let matched = integer_match(node(&ty, x.clone()), 990_402, 0, 1);
        let (joined, work) = crate::instrumentation::measure_deterministic_work(|| {
            graph.are_integer_equal(&matched, &plus(x.clone(), 1))
        });
        assert!(joined);
        work
    });
    assert_constant("unrelated graph", &costs);
}

#[test]
fn a_union_without_a_constructor_does_no_match_work() {
    let ty = integer_model();
    let costs = SIZES.map(|count| {
        let _session = crate::kernel::VerificationSession::enter();
        let mut graph = EqualityGraph::default();
        let s = variable(&ty, 990_501);
        for i in 0..count as i64 {
            let matched = integer_match(s.clone(), 996_000 + i as u64, 0, i);
            graph.are_integer_equal(&matched, &IntegerTerm::constant_i64(0));
        }
        let t = variable(&ty, 990_502);
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            graph.add_algebraic_equality(&t, &s)
        });
        work
    });
    assert_constant("constructor-free union", &costs);
}

#[test]
fn a_constructor_match_under_shared_sums_is_interned_once() {
    let ty = integer_model();
    for depth in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let field = IntegerTerm::Variable(Variable(970_101));
        let mut left: crate::kernel::SharedIntegerTerm =
            integer_match(node(&ty, field.clone()), 970_102, 0, 0).into();
        let mut right: crate::kernel::SharedIntegerTerm = plus(field, 0).into();
        for _ in 0..depth {
            left = IntegerTerm::Add(left.clone(), left).into();
            right = IntegerTerm::Add(right.clone(), right).into();
        }
        let graph = EqualityGraph::default();
        let (joined, work) = crate::instrumentation::measure_deterministic_work(|| {
            graph.are_integer_equal(left.as_ref(), right.as_ref())
        });
        assert!(joined, "depth {depth}");
        assert!(work <= 64 * depth + 1024, "{depth}: {work}");
    }
}
