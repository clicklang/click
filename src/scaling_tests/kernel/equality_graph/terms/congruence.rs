// Scaling tests of `src/kernel/equality_graph/terms/congruence.rs` (module
// `root_bool_call_tests`): deterministic work measured at several input sizes.
// Included into its `scaling_tests` module; see "Scaling tests" in
// `docs/internals/testing.md`.

use super::*;

/// Interning a Boolean call from its root is linear in its arity and does
/// not grow with unrelated classes already in the graph.
#[test]
fn root_bool_call_interning_scales_with_arity_not_the_graph() {
    let mut per_argument = Vec::new();
    for arity in [8u64, 16, 32] {
        for unrelated in [16u64, 64, 256] {
            let _session = crate::kernel::VerificationSession::enter();
            let mut graph = TermClasses::default();
            for i in 0..unrelated {
                let other = KernelTerm::fixture_call(
                    KernelType::Bool,
                    "unrelated_guard".into(),
                    root_call_arguments(900_000 + 8 * i),
                );
                graph.bool_atom_node(BooleanOperandView::Shared(&other));
            }
            let arguments = (0..arity / 3 + 1)
                .flat_map(|i| root_call_arguments(994_000 + 8 * i))
                .take(arity as usize)
                .collect::<Vec<_>>();
            let call = KernelTerm::fixture_call(KernelType::Bool, "root_guard".into(), arguments);
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                graph.bool_atom_node(BooleanOperandView::Shared(&call))
            });
            per_argument.push((arity, unrelated, work));
            assert!(
                work < 40 * arity as usize,
                "arity={arity}, unrelated={unrelated}, work={work}"
            );
        }
    }
    // Unrelated classes do not change the work for one arity.
    for chunk in per_argument.chunks(3) {
        assert!(
            chunk.iter().all(|(_, _, work)| *work == chunk[0].2),
            "{per_argument:?}"
        );
    }
}

/// Interning an algebraic argument from its root is linear in its depth and
/// does not grow with unrelated algebraic values already in the graph.
#[test]
fn root_algebraic_interning_scales_with_depth_not_the_graph() {
    let mut measured = Vec::new();
    for depth in [8u64, 16, 32] {
        for unrelated in [16u64, 64, 256] {
            let _session = crate::kernel::VerificationSession::enter();
            let mut graph = TermClasses::default();
            for i in 0..unrelated {
                let other = KernelTerm::fixture_call(
                    KernelType::Bool,
                    "unrelated_guard".into(),
                    mixed_call_arguments(2_000_000 + 1_000 * i, 2),
                );
                graph.bool_atom_node(BooleanOperandView::Shared(&other));
            }
            let call = KernelTerm::fixture_call(
                KernelType::Bool,
                "root_guard".into(),
                mixed_call_arguments(996_000, depth),
            );
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                graph.bool_atom_node(BooleanOperandView::Shared(&call))
            });
            measured.push((depth, unrelated, work));
            assert!(
                work < 120 * depth as usize + 600,
                "depth={depth}, unrelated={unrelated}, work={work}"
            );
        }
    }
    for chunk in measured.chunks(3) {
        assert!(
            chunk.iter().all(|(_, _, work)| *work == chunk[0].2),
            "{measured:?}"
        );
    }
}

/// A shared algebraic root is walked once: each further use of it costs
/// the same few units, whatever the value's depth.
#[test]
fn shared_algebraic_roots_are_walked_once() {
    let mut per_use = Vec::new();
    for depth in [8u64, 16, 32] {
        let mut work_at = Vec::new();
        for uses in [8usize, 16, 32] {
            let _session = crate::kernel::VerificationSession::enter();
            let mut graph = TermClasses::default();
            let value = KernelTermImport::default().algebraic(&mix_value(997_000, depth));
            let call =
                KernelTerm::fixture_call(KernelType::Bool, "root_guard".into(), vec![value; uses]);
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                graph.bool_atom_node(BooleanOperandView::Shared(&call))
            });
            work_at.push(work);
        }
        // Equal increments per added use, independent of the depth.
        let step = (work_at[1] - work_at[0]) / 8;
        assert_eq!(
            work_at[2] - work_at[1],
            16 * step,
            "depth={depth}: {work_at:?}"
        );
        per_use.push(step);
    }
    assert!(
        per_use.iter().all(|step| *step == per_use[0] && *step < 16),
        "{per_use:?}"
    );
}

/// Every level uses the previous open expression twice. Expanding the
/// written occurrences would make the tree exponential. Closure instead
/// changes one shared signature at each affected level.
#[test]
fn scoped_registration_and_substitution_follow_the_shared_body() {
    use crate::instrumentation::measure_deterministic_work as measure;
    let samples = [16usize, 64, 256].map(|depth| {
        let _session = crate::kernel::VerificationSession::enter();
        let mut graph = TermClasses::default();
        let [x, y] = [985_610, 985_611].map(integer_variable);
        let [a, b] = [&x, &y].map(|free| {
            let mut body = integer_add(integer_variable(1), free.clone());
            for _ in 0..depth {
                body = integer_add(body.clone(), body);
            }
            fold([1, 2], body)
        });
        let ([p, q], register) = measure(|| [&a, &b].map(|v| value_node(&mut graph, v).0));
        assert_ne!(graph.root(p), graph.root(q));
        let [left, right] = [&x, &y].map(|v| value_node(&mut graph, v).0);
        let (_, merge) = measure(|| graph.join(MergeRule::IntegerEquality, (left, right)));
        assert_eq!(graph.root(p), graph.root(q));
        let (_, warm) = measure(|| value_node(&mut graph, &a));
        (register, merge, warm)
    });
    for [(r, m, w), (register, merge, warm)] in samples.array_windows() {
        assert!(*r > 0 && *register <= 5 * r, "{samples:?}");
        assert!(*m > 0 && *merge <= 5 * m, "{samples:?}");
        assert_eq!(warm, w, "{samples:?}");
    }
}
