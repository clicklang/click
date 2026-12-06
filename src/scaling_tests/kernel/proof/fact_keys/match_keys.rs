use super::*;

#[test]
fn match_alpha_identity_work_scales_with_selected_arms() {
    let samples = [16, 64, 256].map(|size| {
        let _session = crate::kernel::VerificationSession::enter();
        let left = selected_match(100, size);
        let right = selected_match(200, size);
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            assert_eq!(key(&left), key(&right));
        });
        (size, work)
    });
    for pair in samples.windows(2) {
        let [(small, sw), (large, lw)] = pair else {
            unreachable!()
        };
        assert!(*sw > 0);
        assert!(lw * small <= sw * large * 2, "{samples:?}");
    }
}

#[test]
fn common_match_alpha_identity_keeps_shared_arm_body() {
    use crate::kernel::{
        KernelMatch, KernelTerm, KernelTermExport, KernelTermImport, KernelType, MachineBinaryOp,
        MachineIntegerType,
    };
    for size in [8, 32, 128] {
        let _session = crate::kernel::VerificationSession::enter();
        let mut left = KernelMatch::import_machine(
            &mut KernelTermImport::default(),
            MachineIntegerType::Int32,
            &selected_match(100, 1),
        )
        .unwrap();
        let mut right = KernelMatch::import_machine(
            &mut KernelTermImport::default(),
            MachineIntegerType::Int32,
            &selected_match(200, 1),
        )
        .unwrap();
        for (matched, id) in [(&mut left, 100), (&mut right, 200)] {
            let mut body =
                KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(id));
            for _ in 0..size {
                body = KernelTerm::machine_binary_shared(
                    MachineIntegerType::Int32,
                    MachineBinaryOp::Add,
                    [body.clone(), body],
                );
            }
            matched.arguments[1] = body;
        }
        let exports = KernelTermExport::machine_export_count();
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            retained_alpha_equivalent(&left, &right)
        });
        assert_eq!(result, Some(true));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(work <= 100 * size + 100, "size={size}, work={work}");
    }
}

#[test]
fn an_algebraic_match_key_is_linear_in_arms_and_nesting() {
    // Arms at one level, then nesting at a fixed arm count: work grows with
    // the match itself, never with the facts held beside it.
    for shape in [[(4, 1), (16, 1), (64, 1)], [(2, 2), (2, 8), (2, 32)]] {
        let samples = shape.map(|(arms, depth)| {
            let _session = crate::kernel::VerificationSession::enter();
            let left = algebraic_match(100, arms, depth);
            let right = algebraic_match(1000, arms, depth);
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                assert_eq!(algebraic_key(&left), algebraic_key(&right));
            });
            (arms * depth, work)
        });
        for pair in samples.windows(2) {
            let [(small, sw), (large, lw)] = pair else {
                unreachable!()
            };
            assert!(*sw > 0);
            assert!(lw * small <= sw * large * 2, "{samples:?}");
        }
    }
}
