use crate::kernel::test_terms::int32_var;

#[test]
fn common_call_rewrite_visits_shared_arguments_once() {
    let mut samples = Vec::new();
    for size in [16, 64, 256] {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int32;
        let mut root =
            KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(995870));
        for _ in 0..size {
            let child = call(format, root);
            root = KernelTerm::machine_binary_shared(
                format,
                MachineBinaryOp::Add,
                [child.clone(), child],
            );
        }
        let from = int32_var(Variable(995870));
        let to = int32_var(Variable(995871));
        let exports = KernelTermExport::machine_export_count();
        let mut rewrite = TermRewrite::for_bits_checked(&from, &to);
        let (result, cold) = crate::instrumentation::measure_deterministic_work(|| {
            rewrite.shared_machine_operand(&root).unwrap()
        });
        assert_eq!(rewrite.refusal(), None);
        assert_ne!(result, root);
        let (_, warm) = crate::instrumentation::measure_deterministic_work(|| {
            assert_eq!(rewrite.shared_machine_operand(&root), Some(result.clone()))
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push((cold, warm));
    }
    for pair in samples.windows(2) {
        assert!(pair[1].0 <= 5 * pair[0].0, "{samples:?}");
        assert_eq!(pair[1].1, pair[0].1, "{samples:?}");
    }
}

#[test]
fn unsized_mixed_calls_rewrite_each_slot_once() {
    use crate::kernel::test_terms::{int32_literal, int32_value, int32_variable};

    let mut samples = Vec::new();
    for size in [4, 16, 64] {
        let _session = VerificationSession::enter();
        let from = int32_variable(996846);
        let to = int32_literal(8);
        let inner = WrittenWordSlot::mixed_slot_fixture(
            "packed".into(),
            (0..size).map(|_| ApplicationSlot::scalar_fixture(int32_value(&from))),
            crate::kernel::DeclaredResultType::int32(),
        );
        let root =
            KernelTerm::written_word_call(MachineIntegerType::Int64, "outer".into(), [inner]);
        let exports = KernelTermExport::machine_export_count();
        let mut rewrite = TermRewrite::for_bits_checked(&from, &to);
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            rewrite.shared_machine_operand(&root).unwrap()
        });
        assert_eq!(rewrite.refusal(), None);
        assert_ne!(root, result);
        for outer in [&root, &result] {
            let Some(("outer", [WrittenWordSlot::MixedCall(inner)])) =
                outer.node().written_word_slots()
            else {
                panic!("nested mixed call");
            };
            assert_eq!(inner.arity(), size);
            assert!(!inner.has_native_output());
            assert!(!outer.node().written_call_has_native_output());
            assert!(inner.parts().1.iter().all(|slot| matches!(slot, ApplicationSlot::Scalar { output, .. } if output.get().is_none())));
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        samples.push(work);
    }
    for pair in samples.windows(2) {
        assert!(pair[1] <= 5 * pair[0], "{samples:?}");
    }
}
