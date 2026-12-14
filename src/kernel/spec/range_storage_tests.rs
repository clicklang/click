use super::*;
#[test]
fn evaluated_memory_range_keeps_existing_common_bounds() {
    let _session = crate::kernel::VerificationSession::enter();
    for ty in [MachineIntegerType::Int32, MachineIntegerType::UInt64] {
        let atom = KernelTerm::variable(KernelType::Program(ty.program_type()), Variable(10993611));
        let root =
            KernelTerm::machine_binary_shared(ty, MachineBinaryOp::Add, [atom.clone(), atom]);
        let state = ExecutionState::new().with_retained_local("bound", root.clone().into());
        let bound = SpecExpression::ProgramExpression(ProgramExpression::Variable("bound".into()));
        let resource = SpecResource::Memory {
            base: SpecExpression::value(ProgramValue::pointer(Address::symbolic(Variable(
                10993612,
            )))),
            start: bound.clone(),
            end: bound,
            element_width: 4,
        };
        let mut execution = ExecutionBudget::default();
        let exports = KernelTermExport::machine_export_count();
        let paths = evaluate_spec_resource_at_state_in(
            SpecScope::new(&state, None, &NO_ALGEBRAIC_BINDINGS),
            &resource,
            &PureFactContext::new(),
            &mut SpecEvaluation::logical(&mut execution),
        )
        .unwrap();
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        let Resource::Memory(range) = &paths[0].0 else {
            panic!("memory");
        };
        assert_eq!(range.retained_bounds().0.root(), Some(&root));
        assert_eq!(range.retained_bounds().1.root(), Some(&root));
        assert_eq!(range.spatial_key().retained_bounds().0.root(), Some(&root));
    }
}

#[test]
fn wide_range_bounds_keep_their_carrier_after_replacement() {
    let _session = crate::kernel::VerificationSession::enter();
    let base = Address::symbolic(Variable(10994025));
    let start = crate::kernel::test_terms::uint64_literal(1 << 63);
    let end =
        crate::kernel::test_terms::machine_variable(MachineIntegerType::UInt64, Variable(10994026));
    let range = MemoryRange::new_wide(
        base.clone(),
        crate::kernel::MachineOperandView::Shared(&start),
        crate::kernel::MachineOperandView::Shared(&end),
        1,
    );
    let exports = KernelTermExport::machine_export_count();
    let replaced = range.with_stored_bounds(
        base,
        crate::kernel::test_terms::stored(start.clone()),
        crate::kernel::test_terms::stored(end.clone()),
    );
    for range in [&range, &replaced] {
        let (lo, hi) = range.retained_bounds();
        for bound in [lo, hi] {
            assert_eq!(bound.value().program_type(), ProgramType::UInt64);
        }
        assert_eq!(lo.operand_view().uint64_constant(), Some(1 << 63));
        assert_eq!(hi.operand_view().variable(), Some(&Variable(10994026)));
        assert_eq!(lo.operand_root(), &start);
        assert_eq!(hi.operand_root(), &end);
    }
    assert_eq!(KernelTermExport::machine_export_count(), exports);
}

#[test]
fn mixed_range_bounds_widen_the_selected_producer_at_its_written_signedness() {
    use MachineIntegerType as T;
    let _session = crate::kernel::VerificationSession::enter();
    let base = Pointer::new(
        Address::symbolic(Variable(10993612)),
        ProgramType::Int32Pointer,
    );
    let end = KernelTerm::variable(KernelType::Program(ProgramType::UInt64), Variable(10993613));
    for (source, spelling) in [
        (T::Int32, MachineCastSpelling::UInt64FromInt32),
        (T::Int64, MachineCastSpelling::UInt64FromInt64),
    ] {
        let variable = KernelTerm::variable(
            KernelType::Program(source.program_type()),
            Variable(10993614),
        );
        let input = KernelTerm::machine_binary_shared(
            source,
            MachineBinaryOp::Add,
            [variable.clone(), variable],
        );
        let exports = KernelTermExport::machine_export_count();
        let range =
            MemoryRange::from_retained_bounds(&base, input.clone().into(), end.clone().into(), 4)
                .unwrap();
        let (lower, upper) = range.retained_bounds();
        assert_eq!(
            lower.root(),
            Some(&KernelTerm::machine_cast_shared(
                spelling,
                source,
                T::UInt64,
                input
            ))
        );
        assert_eq!(upper.root(), Some(&end));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
    }
    let small = KernelTerm::machine_word(T::UInt64, 3);
    let negative = KernelTerm::machine_word(T::Int32, u128::from(u32::MAX));
    assert!(
        MemoryRange::from_retained_bounds(&base, negative.clone().into(), small.into(), 4)
            .is_none()
    );
    let wide = MemoryRange::from_retained_bounds(&base, negative.into(), end.into(), 4).unwrap();
    assert_eq!(
        wide.retained_bounds().0.root(),
        Some(&KernelTerm::machine_word(T::UInt64, u128::from(u64::MAX)))
    );
}

#[test]
fn loadable_specification_keeps_the_selected_end_producer() {
    let _session = crate::kernel::VerificationSession::enter();
    let state = ExecutionState::new();
    let base = SpecExpression::value(ProgramValue::pointer(Address::symbolic(Variable(10994027))));
    let start = SpecExpression::value(ProgramValue::Int32(
        crate::kernel::RetainedInt32::from_written_word(0u32.into()),
    ));
    for carrier in [ProgramType::Int32, ProgramType::UInt64] {
        let end =
            KernelTerm::fixture_call(KernelType::Program(carrier), "selected_end".into(), vec![]);
        let end_expression = SpecExpression::value(ExecutionValue::Shared(end.clone()));
        let exports = KernelTermExport::machine_export_count();
        let mut execution = ExecutionBudget::default();
        let paths = lower_spec_memory_loadable_at_state_in(
            SpecScope::new(&state, None, &NO_ALGEBRAIC_BINDINGS),
            &SpecPoint::Current,
            &base,
            &start,
            &end_expression,
            1,
            &PureFactContext::new(),
            &mut SpecEvaluation::logical(&mut execution),
            false,
        )
        .unwrap();
        let [path] = paths.as_slice() else {
            panic!("one loadable path")
        };
        let Proposition::MemoryLoadable { bytes, wide, .. } = &path.proposition else {
            panic!("loadable proposition")
        };
        assert_eq!(*wide, carrier == ProgramType::UInt64);
        assert_eq!(bytes.root(), Some(&end));
        assert_eq!(KernelTermExport::machine_export_count(), exports);
        assert!(!end.has_cached_native_argument());
    }
}

mod scaling_tests {
    use super::*;
    include!("../../scaling_tests/kernel/spec/range_storage_tests.rs");
}
