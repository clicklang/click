use crate::kernel::test_terms as roots;
// Scaling tests of `src/kernel/assumptions/condition_reasoning/order_paths.rs` (module `constant_order_path_tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

fn var(id: u64) -> crate::kernel::KernelTerm {
    roots::int32_var(Variable(id))
}

fn order(
    context: PureFactContext,
    lower: crate::kernel::KernelTerm,
    upper: crate::kernel::KernelTerm,
) -> PureFactContext {
    context.assume_condition_field(roots::root_condition::signed_less_equal(lower, upper), true)
}

/// A walk from a constant reads only the facts related to its target.
///
/// Every held resource contributes a fact such as `0 <= x.value`. The walk
/// that call havoc runs for each cell asks whether an element index is
/// nonnegative, from the constant `0`; it must not enumerate every fact
/// whose lower end is a constant, nor what those facts reach.
#[test]
fn constant_start_order_path_scales_flat_in_unrelated_constant_bounds() {
    for hit in [false, true] {
        let mut samples = Vec::new();
        for size in [16_u64, 32, 64, 128] {
            let _session = crate::kernel::VerificationSession::enter();
            let index = var(760_000);
            let middle = var(760_001);
            let mut context = PureFactContext::new();
            if hit {
                context = order(context, roots::int32_literal(0), middle.clone());
                context = order(context, middle, index.clone());
            }
            for id in 0..size {
                let held = var(761_000 + id);
                context = order(context, roots::int32_literal(0), held.clone());
                context = order(context, held, var(762_000 + id));
            }
            let (proved, work) = crate::instrumentation::measure_deterministic_work(|| {
                context.has_exact_order_path_views(
                    crate::kernel::MachineOperandView::Shared(&roots::int32_literal(0)),
                    crate::kernel::MachineOperandView::Shared(&index),
                    false,
                )
            });
            assert_eq!(proved, hit);
            samples.push((size, work));
        }
        for pair in samples.windows(2) {
            assert!(
                pair[1].1 <= pair[0].1 + 8,
                "order walk from a constant grew with unrelated bounds (hit: {hit}): {samples:?}"
            );
        }
    }
}

/// A related chain costs its length.
#[test]
fn constant_start_order_path_scales_linearly_in_chain_length() {
    let mut samples = Vec::new();
    for length in [8_u64, 16, 32, 64] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut context = order(
            PureFactContext::new(),
            roots::int32_literal(0),
            var(765_000),
        );
        for id in 0..length {
            context = order(context, var(765_000 + id), var(765_001 + id));
        }
        let target = var(765_000 + length);
        let (proved, work) = crate::instrumentation::measure_deterministic_work(|| {
            context.has_exact_order_path_views(
                crate::kernel::MachineOperandView::Shared(&roots::int32_literal(0)),
                crate::kernel::MachineOperandView::Shared(&target),
                false,
            )
        });
        assert!(proved);
        samples.push((length, work));
    }
    for pair in samples.windows(2) {
        assert!(
            pair[1].1 <= pair[0].1.saturating_mul(2) + 16,
            "order walk grew faster than its chain: {samples:?}"
        );
    }
}

/// The evidence walk from a constant reads only the facts that can reach
/// its end: every held resource's `0 <= x` fact is a constant-lower edge,
/// and the checking callers (store effects, index ranges) run this walk.
#[test]
fn constant_start_order_evidence_scales_flat_in_unrelated_constant_bounds() {
    for hit in [false, true] {
        let mut samples = Vec::new();
        for size in [16_u64, 32, 64, 128] {
            let _session = crate::kernel::VerificationSession::enter();
            let index = var(766_000);
            let middle = var(766_001);
            let mut context = PureFactContext::new();
            if hit {
                context = order(context, roots::int32_literal(0), middle.clone());
                context = order(context, middle, index.clone());
            }
            for id in 0..size {
                let held = var(767_000 + id);
                context = order(context, roots::int32_literal(0), held.clone());
                context = order(context, held, var(768_000 + id));
            }
            let (evidence, work) = crate::instrumentation::measure_deterministic_work(|| {
                context.exact_signed_order_path_evidence(
                    crate::kernel::MachineOperandView::Shared(&roots::int32_literal(0)),
                    crate::kernel::MachineOperandView::Shared(&index),
                    false,
                )
            });
            assert_eq!(evidence.is_some(), hit);
            samples.push((size, work));
        }
        for pair in samples.windows(2) {
            assert!(
                pair[1].1 <= pair[0].1 + 8,
                "order evidence from a constant grew with unrelated bounds (hit: {hit}): {samples:?}"
            );
        }
    }
}
