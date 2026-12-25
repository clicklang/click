use super::*;
use crate::kernel::test_terms::{int32_literal, int32_var, root_condition, uint64_literal};

fn growing_prefixes(unresolved: bool, cancel: bool) {
    let mut samples = Vec::new();
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = MachineIntegerType::Int32;
        let base = KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(982001));
        let other = if unresolved {
            KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(982002))
        } else {
            base.clone()
        };
        let zero = int32_literal(0).with_machine_observation_type(ty);
        let observe =
            |root| IntegerTerm::Machine(SharedMachineIntegerTerm::from_shared(ty, root).unwrap());
        let mut root = base.clone();
        let mut context = PureFactContext::new();
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for n in 0..size {
                root = if cancel {
                    let sum = KernelTerm::machine_binary_shared(ty, Op::Add, [root, other.clone()]);
                    KernelTerm::machine_binary_shared(ty, Op::Subtract, [sum, other.clone()])
                } else {
                    KernelTerm::machine_binary_shared(ty, Op::Add, [root, zero.clone()])
                };
                context = context.assume_condition_field(
                    root_condition::int32_equal(
                        int32_var(Variable(982010 + n as u64)),
                        int32_literal(n as u32),
                    ),
                    true,
                );
                let goal = crate::kernel::IntegerComparisonOperator::Equal
                    .condition(observe(root.clone()), observe(other.clone()));
                assert_eq!(
                    context.decide_boolean_operand(goal.producer_view()),
                    if unresolved { None } else { Some(true) }
                );
            }
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push(work);
    }
    assert!(
        samples.windows(2).all(|p| p[1] <= p[0] * 5 + 100),
        "unresolved={unresolved}, cancel={cancel}: {samples:?}"
    );
}

#[test]
fn successful_zero_prefixes_reuse_word_classes() {
    growing_prefixes(false, false);
}
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.7s in the parallel gate"]
fn unresolved_zero_prefixes_reuse_word_classes() {
    growing_prefixes(true, false);
}
#[test]
fn successful_cancellation_prefixes_reuse_word_classes() {
    growing_prefixes(false, true);
}
#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.8s in the parallel gate"]
fn unresolved_cancellation_prefixes_reuse_word_classes() {
    growing_prefixes(true, true);
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: 0.6s in the parallel gate"]
fn wide_mask_queries_retain_growing_shared_operands() {
    use crate::kernel::MachineOperandView as V;
    use crate::kernel::machine_integer::comparison::condition_for_operand_views;
    let mut samples = Vec::new();
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let ty = MachineIntegerType::UInt64;
        let literal = |n| uint64_literal(n).with_machine_observation_type(ty);
        let mut root =
            KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(983101));
        let one = literal(1);
        let mask = literal(8);
        let zero = literal(0);
        let bound = uint64_literal(8);
        let mut context = PureFactContext::new();
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..size {
                root = KernelTerm::machine_binary_shared(ty, Op::Multiply, [root, one.clone()]);
                let guard = condition_for_operand_views(
                    ty,
                    CompareRelation::LessThan,
                    [V::Shared(&root), V::Shared(&bound)],
                );
                context = context.assume_condition_field(guard, true);
                let masked = KernelTerm::machine_binary_shared(
                    ty,
                    Op::BitwiseAnd,
                    [root.clone(), mask.clone()],
                );
                let goal = condition_for_operand_views(
                    ty,
                    CompareRelation::Equal,
                    [V::Shared(&masked), V::Shared(&zero)],
                );
                assert_eq!(
                    context.decide_boolean_operand(goal.producer_view()),
                    Some(true)
                );
            }
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push(work);
    }
    assert!(
        samples.windows(2).all(|p| p[1] <= p[0] * 5 + 100),
        "{samples:?}"
    );
}

#[test]
fn a_written_guard_keeps_its_read_after_a_store() {
    use crate::kernel::test_terms::machine_value;
    use crate::kernel::{Address, ExecutionState, LoadKind, VerificationSession};

    for (format, kind) in [
        (MachineIntegerType::Int32, LoadKind::Int32),
        (MachineIntegerType::UInt32, LoadKind::UInt32),
    ] {
        let mut baseline = None;
        for size in [0, 16, 128] {
            let _session = VerificationSession::enter();
            let stored =
                KernelTerm::variable(KernelType::Program(format.program_type()), Variable(982051));
            let cell = Address::symbolic(Variable(982052));
            let mut state = ExecutionState::new().begin_function_entry_memory();
            for i in 0..size {
                let other = Address::symbolic(Variable(982060 + i));
                let memory = state
                    .memory()
                    .clone()
                    .store(other, machine_value(format, stored.clone()));
                state = state.with_memory(memory);
            }
            let memory = state
                .memory()
                .clone()
                .store(cell.clone(), machine_value(format, stored.clone()));
            let point = state.with_memory(memory).program_point().for_exact_read();
            let load = crate::kernel::eval::select_exact_scalar_cell(&point, &cell, kind, 4)
                .selected_scalar_operand(format, kind);
            let root =
                KernelTerm::boolean_comparison_raw(format, CompareRelation::Equal, [load, stored]);
            let guard = BooleanOperandView::Shared(&root);
            let (written, work) = crate::instrumentation::measure_deterministic_work(|| {
                PureFactContext::decide_intrinsic_operand_as_written(guard)
            });
            assert_eq!(written, None, "{format:?}");
            assert_eq!(
                work,
                *baseline.get_or_insert(work),
                "{format:?}, size={size}"
            );
            assert_eq!(PureFactContext::decide_intrinsic_operand(guard), Some(true));
            assert_eq!(
                PureFactContext::decide_intrinsic_operand_as_written(guard),
                None
            );
        }
    }
}
