use super::*;
use crate::kernel::test_terms as roots;

#[test]
fn signedness_casts_retain_growing_prefixes_without_exports() {
    for (signed, unsigned) in PAIRS {
        let mut previous = None;
        for size in [16, 64, 256] {
            let _session = VerificationSession::enter();
            let mut root = roots::machine_variable(signed, Variable(995425));
            let exports = KernelTermExport::machine_export_count();
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                for _ in 0..size {
                    root = shared_machine::cast_signedness(
                        &SpecValue::Shared(root.clone()),
                        unsigned.program_type(),
                    )
                    .unwrap();
                    root = shared_machine::cast_signedness(
                        &SpecValue::Shared(root.clone()),
                        signed.program_type(),
                    )
                    .unwrap();
                    root = KernelTerm::machine_binary_shared(
                        signed,
                        MachineBinaryOp::Add,
                        [root.clone(), roots::machine_literal(signed, 1)],
                    );
                }
            });
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            if let Some(before) = previous {
                assert!(
                    work <= before * 5 + 8,
                    "{signed:?}: {size}: {work} vs {before}"
                );
            }
            previous = Some(work);
        }
    }
}

#[test]
fn opaque_signedness_cast_chains_keep_shared_parents() {
    for (signed, unsigned) in PAIRS {
        let mut previous = None;
        for size in [16, 64, 256] {
            let _session = VerificationSession::enter();
            let slot = crate::kernel::WrittenWordSlot::rewritten_argument(roots::machine_variable(
                signed,
                Variable(995426),
            ))
            .unwrap();
            let mut root =
                KernelTerm::written_word_call(signed, "opaque_cast_scaling".into(), [slot]);
            let exports = KernelTermExport::machine_export_count();
            let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                for _ in 0..size {
                    root = shared_machine::cast_signedness(
                        &SpecValue::Shared(root),
                        unsigned.program_type(),
                    )
                    .unwrap();
                    assert!(!root.requires_native_argument_input());
                    root = shared_machine::cast_signedness(
                        &SpecValue::Shared(root),
                        signed.program_type(),
                    )
                    .unwrap();
                }
            });
            assert_eq!(KernelTermExport::machine_export_count(), exports);
            if let Some(before) = previous {
                assert!(
                    work <= before * 5 + 8,
                    "{signed:?}: {size}: {work} vs {before}"
                );
            }
            previous = Some(work);
        }
    }
}
