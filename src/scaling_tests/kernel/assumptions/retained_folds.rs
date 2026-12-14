use super::*;
use crate::kernel::{
    ExecutionValue, KernelFoldIndex, KernelIntegerOperator, KernelTermExport, KernelTermImport,
};

#[test]
fn common_fold_read_dependencies_visit_shared_bodies_once_and_recheck_states() {
    for size in [16, 64, 256] {
        let _session = crate::kernel::VerificationSession::enter();
        let current = SymbolicMemory::new();
        let pointer = Address::symbolic(Variable(972000));
        let later = current.clone().store(
            pointer.clone(),
            crate::kernel::test_terms::int32_literal_value(1),
        );
        let read = IntegerTerm::Machine(SharedMachineIntegerTerm::intern(
            MachineIntegerType::Int32,
            OldMachineTerm::read_named(
                ProgramPoint::at(&(crate::kernel::intern_memory_ref(&current))),
                Box::new(pointer.clone()),
                LoadKind::Int32,
            ),
        ));
        let mut body = KernelTermImport::default().integer(&read.into());
        for _ in 0..size {
            body =
                KernelTerm::integer_operation(KernelIntegerOperator::Add, vec![body.clone(), body])
                    .unwrap();
        }
        let zero = KernelTerm::integer_literal(0.into());
        let fold = KernelFold::new(
            KernelFoldIndex::Integer,
            Variable(972001),
            Variable(972002),
            [zero.clone(), zero.clone(), zero, body],
        )
        .unwrap();
        let exports = KernelTermExport::machine_export_count();
        for memory in [&current, &later, &current] {
            let mut loads = Vec::new();
            let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
                MemoryLoadCollector::new(memory, &mut loads).fold(&fold, None)
            });
            result.unwrap();
            assert!(work <= 8 * (size + 1) + 64, "size={size}, work={work}");
            if std::ptr::eq(memory, &current) {
                assert_eq!(loads, vec![(pointer.clone(), 4)]);
            } else {
                assert!(loads.is_empty());
            }
        }
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
}

#[test]
fn nested_machine_fold_dependencies_share_initial_and_body_subgraphs() {
    use crate::kernel::{KernelTerm, KernelType, MachineBinaryOp, MachineOperandView};
    for size in [4, 8, 16] {
        let _session = crate::kernel::VerificationSession::enter();
        let memory = SymbolicMemory::new();
        let pointer = Address::symbolic(Variable(972010));
        let read = OldMachineTerm::read_named(
            ProgramPoint::at(&(crate::kernel::intern_memory_ref(&memory))),
            Box::new(pointer.clone()),
            LoadKind::Int32,
        );
        let format = MachineIntegerType::Int32;
        let mut child =
            KernelTerm::retained_machine_operand(format, MachineOperandView::Old(&read));
        let zero = KernelTerm::retained_machine_operand(
            format,
            MachineOperandView::Old(&OldMachineTerm::constant(0)),
        );
        let bound = KernelTerm::variable(KernelType::Program(ProgramType::Int32), Variable(972011));
        let mut last = None;
        for _ in 0..size {
            let initial = KernelTerm::machine_binary_shared(
                format,
                MachineBinaryOp::Add,
                [child.clone(), zero.clone()],
            );
            let body = KernelTerm::machine_binary_shared(
                format,
                MachineBinaryOp::Subtract,
                [child, zero.clone()],
            );
            let fold = KernelFold::new(
                KernelFoldIndex::Int32,
                Variable(972012),
                Variable(972013),
                [zero.clone(), bound.clone(), initial, body],
            )
            .unwrap();
            child = fold.clone().into_term();
            last = Some(fold);
        }
        let before = KernelTermExport::machine_export_count();
        let mut loads = Vec::new();
        let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
            MemoryLoadCollector::new(&memory, &mut loads).fold(last.as_ref().unwrap(), None)
        });
        result.unwrap();
        // The two distinct leaf arithmetic parents each report the same read,
        // as existing dependency collection permits. Nested sharing must not
        // multiply these reports or the work.
        assert_eq!(loads, vec![(pointer.clone(), 4), (pointer, 4)]);
        assert_eq!(KernelTermExport::machine_export_count(), before);
        assert!(work <= 150 * size + 100, "size={size}, work={work}");
    }
}

#[test]
fn boolean_fold_dependencies_use_the_written_carrier_and_read_point() {
    let _session = crate::kernel::VerificationSession::enter();
    let current = SymbolicMemory::new();
    let address = Address::symbolic(Variable(972020));
    let later = current.clone().store_retained(
        address.clone(),
        ExecutionValue::Shared(KernelTerm::machine_word(MachineIntegerType::Int8, 1)),
    );
    let read = crate::kernel::test_terms::read_root(
        MachineIntegerType::UInt8,
        ProgramPoint::at(&intern_memory_ref(&current)),
        address.clone(),
        LoadKind::Int8,
    );
    let value = ProgramValue::Bool(crate::kernel::RetainedBool::from_test_root(read.clone()));
    let root = KernelTermImport::default().argument(&PureFunctionArgument::Value(value));
    let Some(PureFunctionArgument::Value(ProgramValue::Bool(argument))) = root.written_argument()
    else {
        panic!("Boolean descriptor")
    };
    assert_eq!(argument.operand_root(), &read);
    let exports = KernelTermExport::machine_export_count();
    for size in [16, 64, 256] {
        for memory in [&current, &later] {
            let mut loads = Vec::new();
            let (result, work) = crate::instrumentation::measure_deterministic_work(|| {
                MemoryLoadCollector::new(memory, &mut loads).common(vec![(&root, Some(8)); size])
            });
            result.unwrap();
            assert!(work <= size + 64, "size={size}, work={work}");
            if std::ptr::eq(memory, &current) {
                assert_eq!(loads, vec![(address.clone(), 1)]);
            } else {
                assert!(loads.is_empty());
            }
        }
    }
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    assert!(!argument.has_compatibility_word());
    assert!(!root.has_cached_native_argument());
}

#[test]
fn floating_guard_dependencies_share_arithmetic_and_recheck_the_selected_memory() {
    use crate::kernel::{ComparisonOperator, FloatBinaryOperator, KernelFloatType};
    for format in [KernelFloatType::Float32, KernelFloatType::Float64] {
        let _session = crate::kernel::VerificationSession::enter();
        let current = SymbolicMemory::new().with_block("guard-read", 8);
        let later = current.clone().with_block("other-guard-cell", 8);
        let address = SymbolicMemory::global_pointer("guard-read");
        let point = ProgramPoint::at(&crate::kernel::intern_memory_ref(&current));
        let read = KernelTerm::float_read(format, point, address.shared().clone());
        for depth in [16, 64, 256, 1024] {
            let mut sum = read.clone();
            for _ in 0..depth {
                sum =
                    KernelTerm::float_binary(format, FloatBinaryOperator::Add, [sum.clone(), sum])
                        .unwrap();
            }
            let comparison = KernelTerm::float_compare(
                format,
                ComparisonOperator::LessThan,
                [sum.clone(), KernelTerm::float_negate(format, sum).unwrap()],
            )
            .unwrap();
            let term = Term::Condition(StoredConditionTerm::from_root(comparison).unwrap());
            let exports = KernelTermExport::float_export_count();
            let machine_exports = KernelTermExport::machine_export_count();
            for (state, expected) in [
                (
                    &current,
                    vec![(address.clone(), format.load_kind().byte_width())],
                ),
                (&later, vec![]),
            ] {
                let (actual, work) = crate::instrumentation::measure_deterministic_work(|| {
                    current_memory_loads_in_term(&term, state)
                });
                assert_eq!(actual.unwrap(), expected);
                assert!(
                    work <= 8 * depth + 100,
                    "{format:?} depth={depth} work={work}"
                );
            }
            assert_eq!(KernelTermExport::machine_export_count(), machine_exports);
            assert_eq!(KernelTermExport::float_export_count(), exports);
            assert!(!read.has_cached_machine_leaf());
        }
    }
}
