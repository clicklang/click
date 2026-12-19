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

/// Each pair differs in its first input. The choice and the final literal
/// keep their identity when the graph updates the indexed parent uses.
#[test]
fn mixed_parent_registration_merge_and_queries_have_separate_costs() {
    use crate::instrumentation::measure_deterministic_work as measure;

    let mut costs = Vec::new();
    for parents in [16, 64, 256] {
        let mut fixed = None;
        for unrelated in [16, 64, 256] {
            let _session = crate::kernel::VerificationSession::enter();
            let mut graph = TermClasses::default();
            let [x, y] = [930_000, 930_001].map(int32_variable);
            let [a, b] = graph.machine_classes(W::Bits32, [Shared(&x), Shared(&y)]);
            let guard = KernelTerm::variable(KernelType::Bool, Variable(930_002));
            let pointer = |id| {
                KernelTerm::shared_pointer_value(
                    Pointer::new(Address::symbolic(Variable(id)), ProgramType::Int32Pointer)
                        .shared()
                        .clone(),
                )
            };
            let choice =
                KernelTerm::written_conditional([guard, pointer(930_003), pointer(930_004)])
                    .unwrap();
            let call = |arg: &KernelTerm, i| {
                KernelTerm::fixture_call(
                    KernelType::Bool,
                    "consumer".into(),
                    vec![arg.clone(), choice.clone(), int32_literal(i)],
                )
            };
            for i in 0..unrelated {
                let other = call(&int32_variable(940_000 + u64::from(i)), i + 4096);
                graph
                    .bool_atom_node(BooleanOperandView::Shared(&other))
                    .unwrap();
            }
            let calls: Vec<_> = (0..parents).map(|i| [call(&x, i), call(&y, i)]).collect();
            let before = crate::omt_census::conversion_count();
            let (pairs, register) = measure(|| {
                calls
                    .iter()
                    .map(|pair| {
                        pair.each_ref().map(|root| {
                            graph
                                .bool_atom_node(BooleanOperandView::Shared(root))
                                .unwrap()
                        })
                    })
                    .collect::<Vec<_>>()
            });
            assert!(pairs.iter().all(|[l, r]| graph.root(*l) != graph.root(*r)));
            let (changed, merge) = measure(|| graph.join(MergeRule::MachineEquality, (a, b)));
            assert!(changed);
            let query = || pairs.iter().all(|[l, r]| graph.root(*l) == graph.root(*r));
            let (equal, first) = measure(query);
            assert!(equal);
            let (equal, repeated) = measure(query);
            assert!(equal);
            assert_eq!(repeated, 0, "the current epoch has already been queried");
            assert_eq!(crate::omt_census::conversion_count(), before);
            let work = [register, merge, first];
            assert_eq!(
                *fixed.get_or_insert(work),
                work,
                "parents={parents} unrelated={unrelated}"
            );
        }
        costs.push(fixed.unwrap());
    }
    for pair in costs.windows(2) {
        for (small, large) in pair[0].iter().zip(pair[1]) {
            assert!(*small > 0 && large <= 5 * small + 32, "{costs:?}");
        }
    }
}
