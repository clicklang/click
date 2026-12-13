use super::*;

// Keep both count-width promotion and signed shifts in the gate, at three
// sizes. The complete type/operator matrix and longer chains run nightly.
#[test]
fn representative_c_shift_prefixes_scale_without_exports() {
    for (a, b, op) in [
        (
            MachineIntegerType::UInt64,
            MachineIntegerType::UInt32,
            MachineBinaryOp::ShiftLeft,
        ),
        (
            MachineIntegerType::Int32,
            MachineIntegerType::Int64,
            MachineBinaryOp::ShiftRight,
        ),
    ] {
        check_c_shift_prefix_scaling(a, b, op, &[2, 8, 32]);
    }
}

#[test]
#[cfg(not(feature = "fast-gate"))]
#[ignore = "nightly: full C shift matrix took 5.60s in isolation"]
fn c_shifts_retain_growing_values_and_count_prefixes_without_exports() {
    for a in [MachineIntegerType::Int32, MachineIntegerType::UInt64] {
        for b in [MachineIntegerType::UInt32, MachineIntegerType::Int64] {
            for op in OPS {
                check_c_shift_prefix_scaling(a, b, op, &[16, 64, 256]);
            }
        }
    }
}

fn check_c_shift_prefix_scaling(
    a: MachineIntegerType,
    b: MachineIntegerType,
    op: MachineBinaryOp,
    sizes: &[usize],
) {
    let mut previous = None;
    for &size in sizes {
        let _session = VerificationSession::enter();
        let mut execution = ExecutionBudget::new();
        let budget = SpecEvaluation::logical(&mut execution);
        let SpecValue::Shared(mut left) = input(
            a,
            &crate::kernel::test_terms::int32_var(Variable(995476)),
            true,
        ) else {
            panic!()
        };
        let SpecValue::Shared(mut count) = input(
            b,
            &crate::kernel::test_terms::int32_var(Variable(995477)),
            true,
        ) else {
            panic!()
        };
        let one = KernelTermImport::default().machine(
            b,
            &crate::kernel::machine_integer::range::constant_word(b, &1.into()).unwrap(),
        );
        let exports = KernelTermExport::machine_export_count();
        let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
            for _ in 0..size {
                count = KernelTerm::machine_binary_shared(
                    b,
                    MachineBinaryOp::Add,
                    [count.clone(), one.clone()],
                );
                left = apply_values(Some(op), &left.into(), &count.clone().into(), &budget)
                    .unwrap()
                    .value;
            }
        });
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        if let Some(before) = previous {
            assert!(
                work <= before * 5 + 8,
                "{a:?}/{b:?} {op:?}: {size}: {work} vs {before}"
            );
        }
        previous = Some(work);
    }
}

#[test]
fn retained_int64_order_uses_root_width_bounds_without_walking_prefixes() {
    let mut previous = None;
    for size in [16, 64, 256] {
        let _session = VerificationSession::enter();
        let format = MachineIntegerType::Int64;
        let mut root =
            KernelTermImport::default().machine(format, &OldMachineTerm::var(Variable(995478)));
        let one = KernelTermImport::default().machine(format, &OldMachineTerm::int64_constant(1));
        for _ in 0..size {
            root = KernelTerm::machine_binary_shared(
                format,
                MachineBinaryOp::Add,
                [root, one.clone()],
            );
        }
        let maximum = OldMachineTerm::int64_constant(i64::MAX);
        let exports = KernelTermExport::machine_export_count();
        let (condition, work) = crate::instrumentation::measure_deterministic_work(|| {
            crate::kernel::machine_integer::comparison::condition_for_operand_views(
                format,
                CompareRelation::LessEqual,
                [
                    MachineOperandView::Shared(&root),
                    MachineOperandView::Old(&maximum),
                ],
            )
        });
        assert_eq!(
            condition,
            crate::kernel::StoredConditionTerm::constant(true)
        );
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        if let Some(before) = previous {
            assert!(work <= before + 8, "{size}: {work} vs {before}");
        }
        previous = Some(work);
    }
}

#[test]
fn rust_shift_chains_keep_original_formats_without_exports() {
    for format in FORMATS {
        for op in OPS {
            let mut previous = None;
            for size in [16, 64, 256] {
                let _session = VerificationSession::enter();
                let mut root = input(
                    format,
                    &crate::kernel::test_terms::int32_var(Variable(995493)),
                    true,
                );
                let count = input(
                    MachineIntegerType::UInt64,
                    &crate::kernel::test_terms::int32_var(Variable(995494)),
                    true,
                );
                let exports = KernelTermExport::machine_export_count();
                let (_, work) = crate::instrumentation::measure_deterministic_work(|| {
                    for _ in 0..size {
                        root = shifts::rust(op, &root, &count).unwrap().value.into();
                    }
                });
                assert_eq!(root.program_type(), format.program_type());
                assert_eq!(KernelTermExport::machine_export_count(), exports);
                if let Some(before) = previous {
                    assert!(
                        work <= before * 5 + 8,
                        "{format:?} {op:?}: {size}: {work} vs {before}"
                    );
                }
                previous = Some(work);
            }
        }
    }
}
