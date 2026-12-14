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
                collect_fold_memory_loads(&fold, memory, &mut loads, None, &mut BTreeSet::new())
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
            collect_fold_memory_loads(
                last.as_ref().unwrap(),
                &memory,
                &mut loads,
                None,
                &mut BTreeSet::new(),
            )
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
                collect_common_memory_loads(
                    vec![(&root, Some(8)); size],
                    memory,
                    &mut loads,
                    &mut BTreeSet::new(),
                )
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
