use super::*;

#[test]
fn match_alpha_identity_work_scales_with_selected_arms() {
    let samples = [16, 64, 256].map(|size| {
        let _session = crate::kernel::VerificationSession::enter();
        let left = selected_match(MachineIntegerType::Int32, 100, size);
        let right = selected_match(MachineIntegerType::Int32, 200, size);
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            assert_eq!(key(&left), key(&right));
        });
        (size, work)
    });
    for [(small, sw), (large, lw)] in samples.array_windows() {
        assert!(*sw > 0);
        assert!(lw * small <= sw * large * 2, "{samples:?}");
    }
}

#[test]
fn common_match_alpha_identity_keeps_shared_arm_body() {
    use crate::kernel::{KernelTerm, KernelTermExport, KernelType, MachineBinaryOp};
    for size in [8, 32, 128] {
        let _session = crate::kernel::VerificationSession::enter();
        let [left, right] = [100, 200].map(|id| {
            let mut body =
                KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(id));
            for _ in 0..size {
                body = KernelTerm::machine_binary_shared(
                    MachineIntegerType::Int32,
                    MachineBinaryOp::Add,
                    [body.clone(), body],
                );
            }
            match_with_bodies(MachineIntegerType::Int32, id, vec![body])
        });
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
        for [(small, sw), (large, lw)] in samples.array_windows() {
            assert!(*sw > 0);
            assert!(lw * small <= sw * large * 2, "{samples:?}");
        }
    }
}

#[test]
fn shared_match_bodies_use_one_result_per_lexical_environment() {
    use crate::kernel::primitives::structure::{Step, Visits};
    let mut samples = Vec::new();
    for depth in [16usize, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let [left, right] = [200, 300].map(|bound| {
            let mut body = machine_variable(format, Variable(bound));
            for _ in 0..depth {
                body = match_with_bodies(format, bound, vec![body.clone(), body]).into_term();
            }
            body
        });
        let mut visits = 0;
        left.visit_slots(Visits::Scoped, |_, _| {
            visits += 1;
            Ok(Step::Descend)
        })
        .unwrap();
        assert_eq!(visits, 2 * depth + 1);
        let key =
            |root| typed::machine_match::<false>(root, &mut fold_keys::bindings(), &mut 0).unwrap();
        let before = crate::omt_census::conversion_count();
        let (equal, work) =
            crate::instrumentation::measure_deterministic_work(|| key(&left) == key(&right));
        assert!(equal);
        assert_eq!(crate::omt_census::conversion_count(), before);
        samples.push(work);
    }
    for pair in samples.windows(2) {
        assert!(pair[0] > 0 && pair[1] <= 5 * pair[0] + 32, "{samples:?}");
    }
}
