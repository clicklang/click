use super::*;
use crate::kernel::test_terms::{int32_literal, int32_var, root_condition};

use crate::kernel::{
    KernelTerm, KernelTermExport, KernelType, MachineBinaryOp, MachineOperandView as V,
};

#[test]
fn state_operand_keys_share_prefixes_in_linear_work() {
    let samples = [16usize, 64, 256].map(|size| {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let mut root =
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(998211));
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..size {
                root = KernelTerm::machine_binary_shared(
                    format,
                    MachineBinaryOp::Add,
                    [root.clone(), root.clone()],
                );
                let key = operand(V::Shared(&root));
                assert_eq!(key, operand(V::Shared(&root)));
                assert!(!key.requires_checked_match());
            }
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        (size, work)
    });
    for pair in samples.windows(2) {
        let [(small, sw), (large, lw)] = pair else {
            unreachable!()
        };
        assert!(lw * small <= sw * large * 2, "{samples:?}");
    }
}

#[test]
fn opaque_state_keys_share_repeated_scalar_arguments() {
    let samples = [8, 32, 128].map(|depth| {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let mut root = int32_var(Variable(998_658));
        let exports = KernelTermExport::machine_export_count();
        for _ in 0..depth {
            root = KernelTerm::machine_word_call(
                format,
                "state_pair".into(),
                vec![root.clone(), root],
            );
        }
        let (key, work) =
            crate::instrumentation::measure_deterministic_work(|| operand(V::Shared(&root)));
        assert!(!key.requires_checked_match());
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        work
    });
    assert!(samples.windows(2).all(|p| p[1] <= p[0] * 5), "{samples:?}");
}

#[test]
fn conditional_state_keys_reuse_growing_shared_arms() {
    let samples = [16usize, 64, 256].map(|size| {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let mut root =
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(998221));
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for index in 0..size {
                let guard = crate::kernel::KernelTermImport::default().stored_condition(
                    &root_condition::int32_equal(
                        int32_var(Variable(998222 + index as u64)),
                        int32_literal(0),
                    ),
                );
                root = KernelTerm::machine_if_shared(format, [guard, root.clone(), root.clone()]);
                let key = operand(V::Shared(&root));
                assert_eq!(key, operand(V::Shared(&root)));
                assert!(!key.requires_checked_match());
            }
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        (size, work)
    });
    for pair in samples.windows(2) {
        let [(small, sw), (large, lw)] = pair else {
            unreachable!()
        };
        assert!(lw * small <= sw * large * 2, "{samples:?}");
    }
}

#[test]
fn floating_operand_keys_share_repeated_children_without_writing_them() {
    use crate::kernel::{FloatBinaryOperator, FloatOperandView, KernelFloatType};
    let mut samples = Vec::new();
    for size in [8, 32, 128] {
        let _session = crate::kernel::VerificationSession::enter();
        let format = KernelFloatType::Float64;
        let mut root =
            KernelTerm::variable(KernelType::Program(ProgramType::Float64), Variable(998_656));
        let exports = KernelTermExport::float_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..size {
                root = KernelTerm::float_binary(
                    format,
                    FloatBinaryOperator::Add,
                    [root.clone(), root.clone()],
                )
                .unwrap();
                let key = float(FloatOperandView::Shared(&root));
                assert!(!key.requires_checked_match());
                assert!(!root.has_cached_machine_leaf());
            }
        });
        assert_eq!(KernelTermExport::float_export_count(), exports);
        samples.push(work);
    }
    assert!(samples.windows(2).all(|p| p[1] <= p[0] * 5), "{samples:?}");
}
