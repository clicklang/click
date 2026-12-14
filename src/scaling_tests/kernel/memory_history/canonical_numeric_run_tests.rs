// Scaling tests of `src/kernel/memory_history.rs` (module `canonical_numeric_run_tests`): deterministic work measured at several
// input sizes. Included into its `scaling_tests` module; see "Scaling
// tests" in `docs/internals/testing.md`.

use super::*;

#[test]
fn deep_canonicalization_preserves_numeric_load_and_copy_runs() {
    let _session = crate::kernel::VerificationSession::enter();
    let base = Address::symbolic(crate::kernel::Variable(7_629_000));
    for element_type in [
        ProgramType::Int8,
        ProgramType::UInt8,
        ProgramType::Int16,
        ProgramType::UInt16,
        ProgramType::Int32,
        ProgramType::UInt32,
        ProgramType::Int64,
        ProgramType::UInt64,
        ProgramType::Int128,
        ProgramType::UInt128,
        ProgramType::Float32,
        ProgramType::Float64,
    ] {
        let width = element_type.byte_width();
        // A retained observable cell deliberately defeats the generic
        // uniform-source representative argument, even though every
        // minted numeric run value remains an atomic load variable.
        let source =
            intern_memory(SymbolicMemory::new().store(base.clone(), crate::kernel::uint8(7)));
        for mode in [
            RunValueMode::Load,
            RunValueMode::Copy {
                source_base: base.offset_by_bytes(width),
            },
        ] {
            let mut costs = Vec::new();
            for size in [16, 64, 4096, 22208, 1048576] {
                let mut holes = IndexIntervals::default();
                holes.insert(3);
                let run = CellRun::new_with_mode(
                    base.clone(),
                    width,
                    element_type,
                    size,
                    source.clone(),
                    mode.clone(),
                    holes,
                );
                let mut memory = SymbolicMemory::new();
                std::sync::Arc::make_mut(&mut memory.cells).add_run(run.clone());
                let (canonical, work) = crate::instrumentation::measure_deterministic_work(|| {
                    canonical_memory_deep(&memory)
                });
                assert_eq!(canonical, memory);
                for index in [0, 1, size - 1] {
                    let value = run.value(index);
                    let bits = match &value {
                        ProgramValue::Float32(bits) => MachineOperandView::Old(bits.old_form()),
                        ProgramValue::Float64(bits) => MachineOperandView::Old(bits.old_form()),
                        value @ (ProgramValue::Int32(_)
                        | ProgramValue::UInt32(_)
                        | ProgramValue::Int8(_)
                        | ProgramValue::UInt8(_)
                        | ProgramValue::Int16(_)
                        | ProgramValue::UInt16(_)
                        | ProgramValue::Int64(_)
                        | ProgramValue::UInt64(_)
                        | ProgramValue::Int128(_)
                        | ProgramValue::UInt128(_)) => value.written_integer_operand().unwrap().1,
                        _ => unreachable!("numeric cell"),
                    };
                    // Scalar run values retain the read even when checking
                    // can resolve its source to a stored literal.
                    assert!(bits.written_read_point().is_some() || bits.variable().is_some());
                    assert_eq!(canonical.cells.get(&run.slot_pointer(index)), Some(value));
                }
                assert!(canonical.cells.get(&run.slot_pointer(3)).is_none());
                costs.push((size, work));
            }
            assert!(
                costs.iter().all(|(_, work)| *work <= costs[0].1 + 128),
                "{costs:?}"
            );
        }
    }
}

#[test]
fn shared_float_expressions_are_canonicalized_once_per_node() {
    let _session = crate::kernel::VerificationSession::enter();
    let format = KernelFloatType::Float64;
    let exports = KernelTermExport::float_export_count();
    let mut costs = Vec::new();
    for size in [16, 64, 256] {
        let mut root = KernelTerm::variable(
            KernelType::Program(format.program_type()),
            crate::kernel::Variable(7_629_020 + size),
        );
        for _ in 0..size {
            root = KernelTerm::float_binary(format, FloatBinaryOperator::Add, [root.clone(), root])
                .unwrap();
        }
        let (canonical, work) =
            crate::instrumentation::measure_deterministic_work(|| structural_root(&root));
        assert_eq!(canonical, root);
        assert!(!root.has_cached_machine_leaf());
        costs.push(work);
    }
    assert!(
        costs[0] > 0 && costs.windows(2).all(|pair| pair[1] <= 4 * pair[0] + 32),
        "{costs:?}"
    );
    assert_eq!(KernelTermExport::float_export_count(), exports);
}
