use super::*;
// Validated loop frames and call summaries retain native bounds; the
// signed run optimization must fall back when it sees one.
#[test]
fn checked_loop_effect_range_keeps_its_wide_endpoint() {
    let _session = crate::kernel::VerificationSession::enter();
    let end = KernelTerm::fixture_call(
        KernelType::Program(ProgramType::UInt64),
        "loop_limit".into(),
        vec![],
    );
    let base = Address::symbolic(Variable(984_501));
    let segment = MemorySegment::new(
        ProgramExpression::value(ProgramValue::pointer(base)),
        ProgramExpression::value(ProgramValue::Int32(
            crate::kernel::RetainedInt32::from_written_word(0u32.into()),
        )),
        ProgramExpression::value(ExecutionValue::Shared(end.clone())),
    );
    let exports = KernelTermExport::machine_export_count();
    let (evaluated, _) = evaluate_loop_effect_segment_with_facts(
        &ExecutionState::new(),
        &segment,
        &PureFactContext::new(),
        &mut ExecutionBudget::default(),
    )
    .unwrap()
    .unwrap();
    assert_eq!(evaluated.kind(), RangeIndexKind::UInt64);
    assert_eq!(evaluated.retained_bounds().1.root(), Some(&end));
    assert_eq!(KernelTermExport::machine_export_count(), exports);
    assert!(!end.has_cached_native_argument());
}

#[test]
fn wide_loop_frames_cover_native_accesses_and_refuse_cross_width_ranges() {
    let base = Address::symbolic(Variable(984_500));
    let wide = MemoryRange::new_wide(
        base.clone(),
        crate::kernel::MachineOperandView::Old(&OldMachineTerm::uint64_constant(0)),
        crate::kernel::MachineOperandView::Old(&OldMachineTerm::uint64_constant(1 << 33)),
        4,
    );
    let segment = wide.clone();
    let facts = PureFactContext::new();
    assert!(loop_effect_segment_contains_range(&segment, &wide, &facts));
    assert!(loop_effect_segment_contains_pointer(
        &segment, &base, 4, &facts
    ));
    let bytes = MemoryRange::new_wide(
        base.clone(),
        crate::kernel::MachineOperandView::Old(&OldMachineTerm::uint64_constant(0)),
        crate::kernel::MachineOperandView::Old(&OldMachineTerm::uint64_constant(1 << 33)),
        1,
    );
    assert!(!loop_effect_segment_contains_range(
        &segment, &bytes, &facts
    ));
    let check = LoopEffectCheck::new(LoopEffect::Mutable(vec![]), None)
        .with_validated_ranges(vec![wide.clone()]);
    let state = ExecutionState::new();
    let mut budget = ExecutionBudget::beside_live_state();
    assert!(
        collect_loop_effect_check_obligations(
            &state,
            &state,
            &[check],
            &ExecutionFacts::new(),
            &[],
            &facts,
            &mut budget
        )
        .unwrap()
        .is_empty()
    );
    let summary = vec![wide];
    let run = crate::kernel::primitives::CellRun::new(
        base,
        4,
        ProgramType::Int32,
        4,
        state.memory().clone().into(),
        crate::kernel::primitives::IndexIntervals::default(),
    );
    assert!(run_slots_clear_of_loop_summaries(&run, &[summary], &facts).is_none());
}
