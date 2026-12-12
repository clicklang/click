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
                let other = KernelTerm::checked_call(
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
            let call = KernelTerm::checked_call(KernelType::Bool, "root_guard".into(), arguments);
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
